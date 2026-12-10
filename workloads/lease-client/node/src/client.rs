// SPDX-License-Identifier: MIT
//! A client node: the crate's real `LockClient` over the store, in sessions of acquire, hold,
//! fenced and timing-guarded acts, then release or abandonment. Each lease's validity intervals
//! are recorded from the crate's test-hook observer; the final check looks for any two sessions
//! both valid at once. The process waits for the driver's start (a node restarted by a fault is
//! started again), and quiesces on the driver's request.
//!
//! The crate is built with its test hooks: the validity observer, and a clock whose rate error
//! is one of `-1%`, 0 or `+1%`, within the configuration's bound (A1). Faults are determinismo's
//! (pauses, restarts, partitions, degraded links, CPU throttling), not the workload's.

use crate::protocol::{TcpStore, CONTROL_PORT, KEY};
use distributed_lock_client::{Config, FencedOutcome, LeaseStatus, LockClient, Validity};
use std::fs::OpenOptions;
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Duration;
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use tokio::net::{TcpListener, TcpStream};
use tokio::time::Instant;

/// The store's and the client's timing: a one-second lease, a heartbeat well inside it, and a
/// request timeout below the heartbeat period. The fixed configuration of the crate's simulation
/// (docs/simulation.md), where the same driver checked P1, P2, P3 and P9.
const CONFIG: Config = Config {
    lease: Duration::from_millis(1_000),
    max_clock_rate_error_ppm: 10_000,
    max_pause: Duration::from_millis(100),
    heartbeat_period: Duration::from_millis(200),
    rpc_timeout: Duration::from_millis(100),
    retry_backoff: Duration::from_millis(20),
};

static STARTED: AtomicBool = AtomicBool::new(false);
static QUIESCE: AtomicBool = AtomicBool::new(false);
static ACTIVE: AtomicUsize = AtomicUsize::new(0);
static ACQUIRED: AtomicU64 = AtomicU64::new(0);
static NOT_ACQUIRED: AtomicU64 = AtomicU64::new(0);
static ERRORS: AtomicU64 = AtomicU64::new(0);
static FENCED_APPLIED: AtomicU64 = AtomicU64::new(0);
static FENCED_REJECTED: AtomicU64 = AtomicU64::new(0);
static FENCED_UNKNOWN: AtomicU64 = AtomicU64::new(0);
static TIMING_ACTS: AtomicU64 = AtomicU64::new(0);
static RELEASED: AtomicU64 = AtomicU64::new(0);
static ABANDONED: AtomicU64 = AtomicU64::new(0);

pub async fn run() {
    let addr = std::env::var("LEASE_STORE_ADDR").unwrap_or_else(|_| "store:7100".to_string());
    let store = TcpStore::new(addr, CONFIG.rpc_timeout);
    let control_port = std::env::var("LEASE_CONTROL_PORT")
        .ok()
        .and_then(|port| port.parse().ok())
        .unwrap_or(CONTROL_PORT);
    tokio::spawn(control_server(control_port));

    // The driver's start, which a restarted node waits for again: the driver sends it every
    // second while it runs. The client, its owner and its clock are built here, after the
    // lineage's snapshot, so each timeline and each restart draws them afresh.
    while !STARTED.load(Ordering::Relaxed) && !QUIESCE.load(Ordering::Relaxed) {
        tokio::time::sleep(Duration::from_millis(50)).await;
    }
    if QUIESCE.load(Ordering::Relaxed) {
        std::future::pending::<()>().await
    }

    let rate_ppm = match determinismo::random_below_named("lease.clock_rate", 3) {
        0 => -(CONFIG.max_clock_rate_error_ppm as i64),
        1 => 0,
        _ => CONFIG.max_clock_rate_error_ppm as i64,
    };
    let client = match LockClient::new(store.clone(), CONFIG) {
        Ok(client) => {
            determinismo::always!(
                true,
                "the client accepts its configuration",
                &determinismo::json!({})
            );
            client
        }
        Err(why) => {
            determinismo::always!(
                false,
                "the client accepts its configuration",
                &determinismo::json!({ "error": format!("{why:?}") })
            );
            std::process::exit(3);
        }
    };
    let client = client
        .with_clock_rate_error(rate_ppm)
        .with_validity_observer(|validity| record_validity(&validity));
    determinismo::event(
        "lease_client_start",
        &determinismo::json!({ "owner": client.owner(), "rate_ppm": rate_ppm, "control_port": control_port }),
    );

    while !QUIESCE.load(Ordering::Relaxed) {
        ACTIVE.fetch_add(1, Ordering::Relaxed);
        session(&client, &store).await;
        ACTIVE.fetch_sub(1, Ordering::Relaxed);
        let idle = determinismo::random_below_named("lease.idle_ms", 500);
        tokio::time::sleep(Duration::from_millis(idle)).await;
    }

    // Quiesced: the process stays up (the driver stops it if it will not), with its control
    // listener answering stats, so leaving the workload is never a node exit.
    std::future::pending::<()>().await
}

async fn control_server(control_port: u16) {
    let listener = match TcpListener::bind(("0.0.0.0", control_port)).await {
        Ok(listener) => {
            determinismo::always!(
                true,
                "the client binds its control port",
                &determinismo::json!({ "port": control_port })
            );
            listener
        }
        Err(why) => {
            determinismo::always!(
                false,
                "the client binds its control port",
                &determinismo::json!({ "error": why.to_string(), "port": control_port })
            );
            std::process::exit(3);
        }
    };
    loop {
        match listener.accept().await {
            Ok((stream, _)) => {
                tokio::spawn(async move {
                    handle_control(stream).await;
                });
            }
            Err(_) => tokio::time::sleep(Duration::from_millis(100)).await,
        }
    }
}

async fn handle_control(stream: TcpStream) {
    let (read_half, mut write_half) = stream.into_split();
    let mut reader = BufReader::new(read_half);
    let mut line = String::new();
    if reader.read_line(&mut line).await.is_err() {
        return;
    }
    let reply = match line.trim() {
        "start" => {
            STARTED.store(true, Ordering::Relaxed);
            "ok".to_string()
        }
        "ping" => "pong".to_string(),
        "quiesce" => {
            QUIESCE.store(true, Ordering::Relaxed);
            let deadline = Instant::now() + Duration::from_secs(15);
            while ACTIVE.load(Ordering::Relaxed) > 0 && Instant::now() < deadline {
                tokio::time::sleep(Duration::from_millis(10)).await;
            }
            "ok".to_string()
        }
        "stats" => format!(
            "acquired={} none={} errors={} fenced_applied={} fenced_rejected={} fenced_unknown={} timing={} released={} abandoned={}",
            ACQUIRED.load(Ordering::Relaxed),
            NOT_ACQUIRED.load(Ordering::Relaxed),
            ERRORS.load(Ordering::Relaxed),
            FENCED_APPLIED.load(Ordering::Relaxed),
            FENCED_REJECTED.load(Ordering::Relaxed),
            FENCED_UNKNOWN.load(Ordering::Relaxed),
            TIMING_ACTS.load(Ordering::Relaxed),
            RELEASED.load(Ordering::Relaxed),
            ABANDONED.load(Ordering::Relaxed),
        ),
        _ => "err".to_string(),
    };
    let _ = write_half.write_all(format!("{reply}\n").as_bytes()).await;
    let _ = write_half.shutdown().await;
}

async fn session(client: &LockClient<TcpStore>, store: &TcpStore) {
    let wait_ms = 300 + determinismo::random_below_named("lease.wait_ms", 2_700);
    let acquired = client.acquire(KEY, Duration::from_millis(wait_ms)).await;
    determinismo::always!(
        acquired.is_ok(),
        "an acquire never fails",
        &determinismo::json!({ "error": acquired.as_ref().err().map(|why| format!("{why:?}")) })
    );
    match acquired {
        Ok(Some(mut lease)) => {
            ACQUIRED.fetch_add(1, Ordering::Relaxed);
            let mut fenced_fatal = false;
            let mut rejection_ok = true;
            determinismo::sometimes!(
                true,
                "a client acquired the lock",
                &determinismo::json!({ "owner": lease.owner(), "fence": lease.fence() })
            );

            let hold_ms = 200 + determinismo::random_below_named("lease.hold_ms", 2_800);
            let hold_end = Instant::now() + Duration::from_millis(hold_ms);
            let mut sequence: u64 = 0;
            let mut history_process = lease.owner();
            loop {
                if QUIESCE.load(Ordering::Relaxed) || Instant::now() >= hold_end {
                    break;
                }
                let guard = lease.guard();
                let valid = lease.is_valid();
                if valid {
                    determinismo::always!(
                        guard.is_some(),
                        "a lease that is valid has a guard",
                        &determinismo::json!({
                            "owner": lease.owner(),
                            "fence": lease.fence(),
                            "status": format!("{:?}", lease.status()),
                        })
                    );
                    if let Some(guard) = guard {
                        let value = format!("{}:{}:{}", lease.owner(), lease.fence(), sequence);
                        sequence += 1;
                        let act = determinismo::random_below_named("lease.act_kind", 100);
                        if act < 30 {
                            // The fenced write is an append to the protected list; its data
                            // value is what Elle checks the reads against.
                            let data = determinismo::random_u64() | 1;
                            let append = format!("[[\"append\",1,{data}]]");
                            history_note(history_process, "invoke", &append);
                            match store.fenced(&guard, &value, data).await {
                                FencedOutcome::Applied => {
                                    history_note(history_process, "ok", &append);
                                    FENCED_APPLIED.fetch_add(1, Ordering::Relaxed);
                                    determinismo::sometimes!(
                                        true,
                                        "a client's fenced write applied",
                                        &determinismo::json!({ "fence": guard.fence })
                                    );
                                }
                                FencedOutcome::Rejected => {
                                    history_note(history_process, "fail", &append);
                                    FENCED_REJECTED.fetch_add(1, Ordering::Relaxed);
                                    determinismo::event(
                                        "lease_client_fenced_rejected",
                                        &determinismo::json!({
                                            "fence": guard.fence,
                                            "owner": guard.owner,
                                        }),
                                    );
                                    // The store no longer names this session. Its next
                                    // heartbeat must find the loss, not keep believing it
                                    // holds the lock. A long pause can leave the timeout and
                                    // the heartbeat's wake-up racing once it resumes, so a
                                    // miss is recorded rather than failed: the `sometimes`
                                    // still requires the normal end to be seen in the run.
                                    let lost = tokio::time::timeout(
                                        Duration::from_secs(3),
                                        lease.wait_lost(),
                                    )
                                    .await;
                                    let ended =
                                        matches!(&lost, Ok(status) if *status != LeaseStatus::Held);
                                    rejection_ok = ended;
                                    if !ended {
                                        determinismo::event(
                                            "lease_rejection_not_ended",
                                            &determinismo::json!({ "status": format!("{lost:?}") }),
                                        );
                                    }
                                    break;
                                }
                                FencedOutcome::Unknown(why) => {
                                    // The store may have appended it: Elle keeps it as an
                                    // indeterminate transaction, and the client's next
                                    // operation is a new process (as the crate's simulation
                                    // does after an unknown outcome).
                                    history_note(history_process, "info", &append);
                                    history_process = history_process_new();
                                    FENCED_UNKNOWN.fetch_add(1, Ordering::Relaxed);
                                    determinismo::sometimes!(
                                        true,
                                        "a client's fenced write outcome was unknown",
                                        &determinismo::json!({ "why": why })
                                    );
                                }
                                FencedOutcome::Retry(why) => {
                                    history_note(history_process, "fail", &append);
                                    determinismo::event(
                                        "lease_fenced_retry",
                                        &determinismo::json!({ "why": why }),
                                    );
                                }
                                FencedOutcome::Fatal(why) => {
                                    history_note(history_process, "fail", &append);
                                    fenced_fatal = true;
                                    determinismo::event(
                                        "lease_fenced_fatal",
                                        &determinismo::json!({ "why": why }),
                                    );
                                    break;
                                }
                            }
                        } else if act < 50 {
                            // A read of the protected list: Elle's other half of list-append.
                            history_note(history_process, "invoke", "[[\"r\",1,null]]");
                            match store.read_data(KEY).await {
                                Ok(list) => {
                                    history_note(history_process, "ok", &history_read(&list));
                                    determinismo::sometimes!(
                                        true,
                                        "a client read the protected list",
                                        &determinismo::json!({ "values": list.len() })
                                    );
                                }
                                Err(why) => {
                                    history_note(history_process, "fail", "[[\"r\",1,null]]");
                                    determinismo::event(
                                        "lease_data_read_failed",
                                        &determinismo::json!({ "why": why }),
                                    );
                                }
                            }
                        } else if store
                            .timing_act(lease.owner(), lease.fence(), &value)
                            .await
                            .is_ok()
                        {
                            TIMING_ACTS.fetch_add(1, Ordering::Relaxed);
                            determinismo::sometimes!(
                                true,
                                "a client's timing-guarded act was taken",
                                &determinismo::json!({ "fence": lease.fence() })
                            );
                        }
                    }
                }
                tokio::time::sleep(Duration::from_millis(20)).await;
            }

            determinismo::always!(
                !fenced_fatal,
                "a client's fenced write never fails fatally",
                &determinismo::json!({ "fatal": fenced_fatal })
            );
            determinismo::always!(
                rejection_ok,
                "a rejected fenced write ends the session",
                &determinismo::json!({ "ok": rejection_ok })
            );

            if matches!(lease.status(), LeaseStatus::Lost) {
                // P5: a client that concluded it lost must not still be the store's session.
                // The read is linearizable; if it still names this owner and fence, the loss
                // was spurious.
                if let Ok(Some(record)) = client.read(KEY).await {
                    let still = record.record.owner == lease.owner()
                        && record.record.fence == lease.fence()
                        && !record.record.released;
                    determinismo::always!(
                        !still,
                        "a lost lease is not still the store's",
                        &determinismo::json!({
                            "owner": lease.owner(),
                            "fence": lease.fence(),
                            "record_owner": record.record.owner,
                            "record_fence": record.record.fence,
                            "record_released": record.record.released,
                        })
                    );
                }
            }

            if determinismo::random_below_named("lease.release", 100) < 70 {
                match lease.release().await {
                    Ok(()) => {
                        RELEASED.fetch_add(1, Ordering::Relaxed);
                        determinismo::sometimes!(
                            true,
                            "a client released its lease",
                            &determinismo::json!({})
                        );
                    }
                    Err(why) => {
                        determinismo::event(
                            "lease_release_incomplete",
                            &determinismo::json!({ "error": format!("{why:?}") }),
                        );
                    }
                }
            } else {
                ABANDONED.fetch_add(1, Ordering::Relaxed);
                drop(lease);
                determinismo::sometimes!(
                    true,
                    "a client abandoned its lease",
                    &determinismo::json!({})
                );
            }
        }
        Ok(None) => {
            NOT_ACQUIRED.fetch_add(1, Ordering::Relaxed);
            determinismo::sometimes!(
                true,
                "an acquire was not acquired before its wait ran out",
                &determinismo::json!({})
            );
        }
        Err(why) => {
            ERRORS.fetch_add(1, Ordering::Relaxed);
            determinismo::event(
                "lease_acquire_failed",
                &determinismo::json!({ "error": format!("{why:?}") }),
            );
            tokio::time::sleep(Duration::from_millis(100)).await;
        }
    }
}

/// One Elle history line for the protected list: the invoke or its outcome, at this moment.
fn history_note(process: u64, kind: &str, value: &str) {
    let line = format!(
        "{{\"process\":{process},\"type\":\"{kind}\",\"f\":\"txn\",\"time\":{},\"value\":{value}}}\n",
        monotonic_ns()
    );
    append("elle", &line);
}

fn history_process_new() -> u64 {
    let process = determinismo::random_u64();
    if process == 0 {
        1
    } else {
        process
    }
}

fn history_read(list: &[u64]) -> String {
    let mut out = String::from("[[\"r\",1,[");
    for (index, value) in list.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        out.push_str(&value.to_string());
    }
    out.push_str("]]]");
    out
}

/// Writes one validity report: from `at` (CLOCK_MONOTONIC ns) until `until` (None: not valid
/// now), as the crate's observer sees each state change. The final check reconstructs each
/// session's intervals from these lines.
fn record_validity(validity: &Validity) {
    let at = monotonic_ns();
    let now = Instant::now();
    let until = validity.until.map(|end| {
        let remaining = end.saturating_duration_since(now);
        at.saturating_add(remaining.as_nanos().min(u64::MAX as u128) as u64)
    });
    let line = format!(
        "V {} {} {} {} {} {}\n",
        KEY,
        validity.owner,
        validity.fence,
        at,
        until
            .map(|value| value.to_string())
            .unwrap_or_else(|| "-".to_string()),
        u8::from(validity.releasing)
    );
    append("lease-validity", &line);
}

fn append(name: &str, line: &str) {
    static APPEND: Mutex<()> = Mutex::new(());
    let directory = std::env::var("LEASE_RECORDS_DIR")
        .unwrap_or_else(|_| "/opt/determinismo/records".to_string());
    let _ = std::fs::create_dir_all(&directory);
    let path = format!("{directory}/{name}.jsonl");
    let _guard = APPEND
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if let Ok(mut file) = OpenOptions::new().create(true).append(true).open(path) {
        let _ = file.write_all(line.as_bytes());
    }
}

#[cfg(target_os = "linux")]
fn monotonic_ns() -> u64 {
    let now = rustix::time::clock_gettime(rustix::time::ClockId::Monotonic);
    (now.tv_sec as u64)
        .saturating_mul(1_000_000_000)
        .saturating_add(now.tv_nsec as u64)
}

#[cfg(not(target_os = "linux"))]
fn monotonic_ns() -> u64 {
    // Local runs (macOS): the wall clock is the one epoch every process shares, so the
    // validity intervals and Elle history times are comparable across clients. The guest uses
    // CLOCK_MONOTONIC, which is system-wide there.
    use std::time::{SystemTime, UNIX_EPOCH};
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos()
        .min(u64::MAX as u128) as u64
}
