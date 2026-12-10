// SPDX-License-Identifier: MIT
//! The lock store: a linearizable map of lock records over a line protocol, with the resources
//! the workload writes (fenced and timing-guarded) and the oracle's checks.
//!
//! Every applied write asserts the protocol's shape at the store: the version moves by one, the
//! fence never decreases, an acquisition claims the next version as its fence, and a heartbeat or
//! release stays inside its session. Every applied fenced write is checked for the record's
//! session, and fenced writes apply in non-decreasing fence order. The store also holds a small
//! share of writes back past the client's request timeout before applying them, so the client
//! sees the ambiguity of a write whose reply was lost: the case `Unknown` exists for.

use crate::protocol::{WireRecord, STORE_PORT};
use distributed_lock_client::StoredRecord;
use std::collections::HashMap;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Duration;
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use tokio::net::tcp::OwnedWriteHalf;
use tokio::net::{TcpListener, TcpStream};

#[derive(Default)]
struct KeyState {
    record: Option<StoredRecord>,
    lease_ms: Option<u64>,
    /// The largest fence any fenced write applied to the key's resource.
    resource_fence: u64,
    /// The protected resource: the values applied fenced writes appended, in order.
    data: Vec<u64>,
}

#[derive(Default)]
struct State {
    keys: HashMap<String, KeyState>,
    writes_applied: u64,
    writes_conflicted: u64,
    acquisitions: u64,
    fenced_applied: u64,
    fenced_rejected: u64,
    late_writes_applied: u64,
    late_writes_rejected: u64,
    late_fenced_applied: u64,
    late_fenced_rejected: u64,
    timing_acts: u64,
}

type Shared = Arc<Mutex<State>>;

pub async fn run() {
    let state: Shared = Arc::default();
    let listener = match TcpListener::bind(("0.0.0.0", STORE_PORT)).await {
        Ok(listener) => {
            determinismo::always!(
                true,
                "the store binds its port",
                &determinismo::json!({ "port": STORE_PORT })
            );
            listener
        }
        Err(why) => {
            determinismo::always!(
                false,
                "the store binds its port",
                &determinismo::json!({ "error": why.to_string() })
            );
            std::process::exit(3);
        }
    };
    determinismo::event(
        "lease_store_start",
        &determinismo::json!({ "port": STORE_PORT }),
    );
    loop {
        match listener.accept().await {
            Ok((stream, _)) => {
                let state = state.clone();
                tokio::spawn(async move {
                    handle(stream, state).await;
                });
            }
            Err(why) => {
                determinismo::event(
                    "lease_store_accept_error",
                    &determinismo::json!({ "error": why.to_string() }),
                );
                tokio::time::sleep(Duration::from_millis(100)).await;
            }
        }
    }
}

async fn handle(stream: TcpStream, state: Shared) {
    let (read_half, write_half) = stream.into_split();
    let mut reader = BufReader::new(read_half);
    let mut line = String::new();
    if reader.read_line(&mut line).await.is_err() {
        return;
    }
    let tokens: Vec<&str> = line.split_whitespace().collect();
    let reply = match tokens.first().copied() {
        Some("P") => "PONG\n".to_string(),
        Some("R") => match tokens.get(1) {
            Some(key) => reply_record(&state, key),
            None => fatal("R needs a key"),
        },
        Some("C") => match parse_cas(&tokens) {
            Some((key, expect, record)) => {
                if late_write() {
                    spawn_late_cas(state, write_half, key, expect, record).await;
                    return;
                }
                apply_cas(&state, &key, expect, record, false)
            }
            None => fatal("C needs a key, an expected version and a record"),
        },
        Some("F") => match parse_fenced(&tokens) {
            Some((key, owner, fence, value, data)) => {
                if late_write() {
                    spawn_late_fenced(state, write_half, key, owner, fence, value, data).await;
                    return;
                }
                apply_fenced(&state, &key, owner, fence, &value, data, false)
            }
            None => fatal("F needs a key, an owner, a fence, a value and data"),
        },
        Some("A") => match parse_timing(&tokens) {
            Some((key, owner, fence, value)) => timing_act(&state, &key, owner, fence, &value),
            None => fatal("A needs a key, an owner, a fence and a value"),
        },
        Some("D") => match tokens.get(1) {
            Some(key) => reply_data(&state, key),
            None => fatal("D needs a key"),
        },
        Some("VERIFY") => verify(&state),
        _ => fatal("unknown command"),
    };
    let mut write_half = write_half;
    let _ = write_half.write_all(reply.as_bytes()).await;
    let _ = write_half.shutdown().await;
}

fn fatal(why: &str) -> String {
    format!("FATAL {why}\n")
}

fn reply_record(state: &Shared, key: &str) -> String {
    let state = state
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    match state.keys.get(key).and_then(|k| k.record) {
        None => "N\n".to_string(),
        Some(record) => {
            let mut out = String::from("R ");
            WireRecord::from_stored(record).write(&mut out);
            out.push('\n');
            out
        }
    }
}

fn reply_data(state: &Shared, key: &str) -> String {
    let state = state
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let mut out = String::from("L");
    if let Some(key_state) = state.keys.get(key) {
        for value in &key_state.data {
            out.push(' ');
            out.push_str(&value.to_string());
        }
    }
    out.push('\n');
    out
}

fn parse_cas(tokens: &[&str]) -> Option<(String, Option<u64>, WireRecord)> {
    if tokens.len() != 9 {
        return None;
    }
    let key = tokens[1].to_string();
    let expect = match tokens[2] {
        "-" => None,
        value => Some(value.parse().ok()?),
    };
    let mut fields = tokens[3..].iter().copied();
    let record = WireRecord::parse(&mut fields)?;
    Some((key, expect, record))
}

fn parse_fenced(tokens: &[&str]) -> Option<(String, u64, u64, String, u64)> {
    if tokens.len() != 6 {
        return None;
    }
    Some((
        tokens[1].to_string(),
        tokens[2].parse().ok()?,
        tokens[3].parse().ok()?,
        tokens[4].to_string(),
        tokens[5].parse().ok()?,
    ))
}

fn parse_timing(tokens: &[&str]) -> Option<(String, u64, u64, String)> {
    if tokens.len() != 5 {
        return None;
    }
    Some((
        tokens[1].to_string(),
        tokens[2].parse().ok()?,
        tokens[3].parse().ok()?,
        tokens[4].to_string(),
    ))
}

/// One write in twenty is applied only after the client's request timeout: a reply lost while
/// the write lands, or a write that lands after its client moved on.
fn late_write() -> bool {
    // The SDK's decisions are a device protocol (an announced decision, then the read that
    // draws it): one at a time, from the store's connection tasks.
    let _guard = sdk_lock();
    determinismo::random_below_named("lease.late_write", 20) == 0
}

fn late_delay_ms() -> u64 {
    let _guard = sdk_lock();
    // Longer than the clients' rpc_timeout (100 ms), short enough to land within a session.
    120 + determinismo::random_below_named("lease.late_ms", 400)
}

fn sdk_lock() -> std::sync::MutexGuard<'static, ()> {
    static LOCK: Mutex<()> = Mutex::new(());
    LOCK.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

async fn spawn_late_cas(
    state: Shared,
    mut write: OwnedWriteHalf,
    key: String,
    expect: Option<u64>,
    record: WireRecord,
) {
    let delay = late_delay_ms();
    tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(delay)).await;
        let reply = apply_cas(&state, &key, expect, record, true);
        let _ = write.write_all(reply.as_bytes()).await;
        let _ = write.shutdown().await;
    });
}

async fn spawn_late_fenced(
    state: Shared,
    mut write: OwnedWriteHalf,
    key: String,
    owner: u64,
    fence: u64,
    value: String,
    data: u64,
) {
    let delay = late_delay_ms();
    tokio::spawn(async move {
        tokio::time::sleep(Duration::from_millis(delay)).await;
        let reply = apply_fenced(&state, &key, owner, fence, &value, data, true);
        let _ = write.write_all(reply.as_bytes()).await;
        let _ = write.shutdown().await;
    });
}

/// Applies a conditional write if the version matches; asserts the protocol's shape either way
/// the record's write was made.
fn apply_cas(
    state: &Shared,
    key: &str,
    expect: Option<u64>,
    record: WireRecord,
    late: bool,
) -> String {
    let new = record.stored();
    let mut state = state
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let key_state = state.keys.entry(key.to_string()).or_default();
    let previous = key_state.record;
    if previous.map(|p| p.record.version) != expect {
        state.writes_conflicted += 1;
        if late {
            state.late_writes_rejected += 1;
        }
        return match previous {
            None => "CONFLICT N\n".to_string(),
            Some(previous) => {
                let mut out = String::from("CONFLICT R ");
                WireRecord::from_stored(previous).write(&mut out);
                out.push('\n');
                out
            }
        };
    }

    let lease_ms = key_state.lease_ms.unwrap_or(record.lease_ms);
    determinismo::always!(
        lease_ms == record.lease_ms,
        "every write of a lock carries the same lease",
        &determinismo::json!({
            "key": key,
            "expected_lease_ms": lease_ms,
            "lease_ms": record.lease_ms,
            "version": record.version,
        })
    );
    key_state.lease_ms = Some(lease_ms);

    let acquisition = match previous {
        None => {
            determinismo::always!(
                record.version == 1 && record.fence == 1 && !record.released,
                "the first write of a lock is its first session",
                &determinismo::json!({
                    "key": key,
                    "version": record.version,
                    "fence": record.fence,
                    "released": record.released,
                })
            );
            true
        }
        Some(previous) => {
            determinismo::always!(
                previous.record.version.checked_add(1) == Some(record.version),
                "a write moves the record's version by one",
                &determinismo::json!({
                    "key": key,
                    "version": record.version,
                    "previous_version": previous.record.version,
                })
            );
            determinismo::always!(
                record.fence >= previous.record.fence,
                "the stored fence never decreases",
                &determinismo::json!({
                    "key": key,
                    "fence": record.fence,
                    "previous_fence": previous.record.fence,
                })
            );
            let acquisition = previous.record.released
                || previous.record.owner != record.owner
                || previous.record.fence != record.fence;
            if acquisition {
                determinismo::always!(
                    record.fence == record.version
                        && record.fence > previous.record.fence
                        && !record.released,
                    "an acquisition claims the next version as its fence",
                    &determinismo::json!({
                        "key": key,
                        "fence": record.fence,
                        "version": record.version,
                        "previous_fence": previous.record.fence,
                        "previous_owner": previous.record.owner,
                        "owner": record.owner,
                        "previous_released": previous.record.released,
                    })
                );
            } else {
                determinismo::always!(
                    record.fence == previous.record.fence
                        && record.owner == previous.record.owner
                        && !previous.record.released,
                    "a heartbeat or release stays in its session",
                    &determinismo::json!({
                        "key": key,
                        "fence": record.fence,
                        "previous_fence": previous.record.fence,
                        "owner": record.owner,
                        "previous_owner": previous.record.owner,
                        "previous_released": previous.record.released,
                    })
                );
            }
            if acquisition {
                if previous.record.released {
                    determinismo::sometimes!(
                        true,
                        "an acquisition followed a release",
                        &determinismo::json!({ "key": key, "fence": record.fence })
                    );
                } else {
                    determinismo::sometimes!(
                        true,
                        "an acquisition took over an unreleased record",
                        &determinismo::json!({
                            "key": key,
                            "fence": record.fence,
                            "previous_owner": previous.record.owner,
                            "owner": record.owner,
                        })
                    );
                }
            }
            acquisition
        }
    };

    key_state.record = Some(new);
    state.writes_applied += 1;
    if acquisition {
        state.acquisitions += 1;
    }
    if late {
        state.late_writes_applied += 1;
        determinismo::sometimes!(
            true,
            "a conditional write applied after its client's timeout",
            &determinismo::json!({ "key": key, "version": record.version })
        );
    }
    log_line(&format!(
        "W {} {} {} {} {} {} {}",
        key,
        record.version,
        record.fence,
        record.owner,
        u8::from(record.released),
        record.writer,
        record.lease_ms
    ));
    "OK\n".to_string()
}

fn apply_fenced(
    state: &Shared,
    key: &str,
    owner: u64,
    fence: u64,
    value: &str,
    data: u64,
    late: bool,
) -> String {
    let mut state = state
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let key_state = state.keys.entry(key.to_string()).or_default();
    let current = key_state.record;
    let matches = current.is_some_and(|record| {
        record.record.owner == owner && record.record.fence == fence && !record.record.released
    });

    determinismo::always!(
        current.is_some(),
        "a fenced write names a lock the store has",
        &determinismo::json!({ "key": key, "owner": owner, "fence": fence })
    );
    if let Some(current) = current {
        determinismo::always!(
            fence <= current.record.fence,
            "a fenced write's fence is not from the future",
            &determinismo::json!({
                "key": key,
                "fence": fence,
                "record_fence": current.record.fence,
                "record_owner": current.record.owner,
                "owner": owner,
            })
        );
        determinismo::always!(
            !(fence == current.record.fence && owner != current.record.owner),
            "a fence names one owner",
            &determinismo::json!({
                "key": key,
                "fence": fence,
                "record_owner": current.record.owner,
                "owner": owner,
            })
        );
    }

    if !matches {
        state.fenced_rejected += 1;
        if late {
            state.late_fenced_rejected += 1;
        }
        determinismo::sometimes!(
            true,
            "a fenced write was rejected",
            &determinismo::json!({ "key": key, "fence": fence, "owner": owner })
        );
        return "REJECTED\n".to_string();
    }

    determinismo::always!(
        fence >= key_state.resource_fence,
        "fenced writes apply in fence order",
        &determinismo::json!({
            "key": key,
            "fence": fence,
            "resource_fence": key_state.resource_fence,
            "owner": owner,
        })
    );
    key_state.resource_fence = key_state.resource_fence.max(fence);
    key_state.data.push(data);
    state.fenced_applied += 1;
    if late {
        state.late_fenced_applied += 1;
        determinismo::sometimes!(
            true,
            "a fenced write applied after its client's timeout",
            &determinismo::json!({ "key": key, "fence": fence })
        );
    }
    log_line(&format!("F {key} {fence} {owner} {value} {data}"));
    "APPLIED\n".to_string()
}

/// A timing-guarded act: an effect on a resource the store does not fence. It is applied and
/// recorded whatever the lock record says; the oracle can compare its fence with earlier acts'.
fn timing_act(state: &Shared, key: &str, owner: u64, fence: u64, value: &str) -> String {
    let mut state = state
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    state.timing_acts += 1;
    log_line(&format!("A {key} {fence} {owner} {value}"));
    "OK\n".to_string()
}

fn verify(state: &Shared) -> String {
    let state = state
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    format!(
        "OK writes={} conflicts={} acquisitions={} fenced={} rejected={} late_rejected={} late_applied={} timing={}\n",
        state.writes_applied,
        state.writes_conflicted,
        state.acquisitions,
        state.fenced_applied,
        state.fenced_rejected,
        state.late_writes_rejected + state.late_fenced_rejected,
        state.late_writes_applied + state.late_fenced_applied,
        state.timing_acts,
    )
}

fn records_path() -> PathBuf {
    let directory = std::env::var("LEASE_RECORDS_DIR")
        .unwrap_or_else(|_| "/opt/determinismo/records".to_string());
    let _ = std::fs::create_dir_all(&directory);
    PathBuf::from(directory).join("lease-store.jsonl")
}

/// Every applied write, fenced write and timing act, in the store's linearization order: the
/// workload's final check reads this file from the runner and checks the shape again, with the
/// whole timeline in hand.
fn log_line(line: &str) {
    static FILE: OnceLock<Mutex<Option<File>>> = OnceLock::new();
    let file = FILE.get_or_init(|| {
        let path = records_path();
        Mutex::new(OpenOptions::new().create(true).append(true).open(path).ok())
    });
    // One write for the whole record (the line and its newline), so a snapshot cannot catch a
    // record torn at the newline.
    let mut record = String::with_capacity(line.len() + 1);
    record.push_str(line);
    record.push('\n');
    if let Ok(mut file) = file.lock() {
        if let Some(file) = file.as_mut() {
            let _ = file.write_all(record.as_bytes());
        }
    }
}
