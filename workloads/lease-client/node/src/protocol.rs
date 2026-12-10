// SPDX-License-Identifier: MIT
//! The store's line protocol and the workload's client of it.
//!
//! The store is linearizable: a read is the record now, a conditional write applies exactly when
//! the record's version is the expected one (`-`: absent), and a fenced write applies exactly
//! when the record still names the guard's owner at its fence and is not released. Every request
//! is one connection, one line, one reply: under a network fault a request whose reply is lost is
//! the ambiguity the lock client's protocol is built for (a write that may have landed).

use distributed_lock_client::{
    CasOutcome, FenceGuard, FencedOutcome, Record, Store, StoreError, StoredRecord,
};
use std::time::Duration;
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use tokio::net::TcpStream;

pub const STORE_PORT: u16 = 7100;
pub const CONTROL_PORT: u16 = 7101;
/// The one lock every client contends for.
pub const KEY: &str = "the-lock";

#[derive(Clone, Copy, Debug)]
pub struct WireRecord {
    pub owner: u64,
    pub fence: u64,
    pub version: u64,
    pub released: bool,
    pub writer: u64,
    pub lease_ms: u64,
}

impl WireRecord {
    pub fn stored(self) -> StoredRecord {
        StoredRecord {
            record: Record {
                owner: self.owner,
                fence: self.fence,
                version: self.version,
                released: self.released,
                writer: self.writer,
            },
            lease_ms: self.lease_ms,
        }
    }

    pub fn from_stored(stored: StoredRecord) -> Self {
        WireRecord {
            owner: stored.record.owner,
            fence: stored.record.fence,
            version: stored.record.version,
            released: stored.record.released,
            writer: stored.record.writer,
            lease_ms: stored.lease_ms,
        }
    }

    pub fn parse<'a>(tokens: &mut impl Iterator<Item = &'a str>) -> Option<Self> {
        Some(WireRecord {
            owner: tokens.next()?.parse().ok()?,
            fence: tokens.next()?.parse().ok()?,
            version: tokens.next()?.parse().ok()?,
            released: match tokens.next()? {
                "1" | "true" => true,
                "0" | "false" => false,
                _ => return None,
            },
            writer: tokens.next()?.parse().ok()?,
            lease_ms: tokens.next()?.parse().ok()?,
        })
    }

    pub fn write(self, out: &mut String) {
        out.push_str(&format!(
            "{} {} {} {} {} {}",
            self.owner,
            self.fence,
            self.version,
            u8::from(self.released),
            self.writer,
            self.lease_ms
        ));
    }
}

/// One request line, one reply line. `Err` is a transport failure (connect, write, read or the
/// timeout): what a client cannot tell from a lost reply.
async fn request(addr: &str, line: &str, timeout: Duration) -> Result<String, String> {
    let work = async {
        let mut stream = TcpStream::connect(addr).await.map_err(|e| e.to_string())?;
        stream.set_nodelay(true).map_err(|e| e.to_string())?;
        stream
            .write_all(line.as_bytes())
            .await
            .map_err(|e| e.to_string())?;
        let mut reader = BufReader::new(stream);
        let mut reply = String::new();
        let read = reader
            .read_line(&mut reply)
            .await
            .map_err(|e| e.to_string())?;
        if read == 0 {
            return Err("the store closed the connection".to_string());
        }
        Ok(reply.trim_end().to_string())
    };
    match tokio::time::timeout(timeout, work).await {
        Ok(result) => result,
        Err(_) => Err("the request timed out".to_string()),
    }
}

#[derive(Clone)]
pub struct TcpStore {
    addr: String,
    timeout: Duration,
}

impl TcpStore {
    pub fn new(addr: String, timeout: Duration) -> Self {
        TcpStore { addr, timeout }
    }

    pub async fn fenced(&self, guard: &FenceGuard, value: &str, data: u64) -> FencedOutcome {
        let line = format!(
            "F {} {} {} {} {}\n",
            guard.key, guard.owner, guard.fence, value, data
        );
        match request(&self.addr, &line, self.timeout).await {
            Ok(reply) if reply == "APPLIED" => FencedOutcome::Applied,
            Ok(reply) if reply == "REJECTED" => FencedOutcome::Rejected,
            Ok(reply) if reply.starts_with("RETRY") => FencedOutcome::Retry(reply),
            Ok(reply) if reply.starts_with("UNKNOWN") => FencedOutcome::Unknown(reply),
            Ok(reply) if reply.starts_with("FATAL") => FencedOutcome::Fatal(reply),
            Ok(reply) => FencedOutcome::Unknown(format!("unexpected reply: {reply}")),
            Err(why) => FencedOutcome::Unknown(why),
        }
    }

    /// The protected resource: the values the store has applied from fenced writes, in order.
    /// A read has no effect; a failed one is just no answer.
    pub async fn read_data(&self, key: &str) -> Result<Vec<u64>, String> {
        let line = format!("D {key}\n");
        match request(&self.addr, &line, self.timeout).await {
            Ok(reply) if reply == "L" => Ok(Vec::new()),
            Ok(reply) if reply.starts_with("L ") => {
                let mut values = Vec::new();
                for token in reply[2..].split_whitespace() {
                    values.push(
                        token
                            .parse()
                            .map_err(|_| format!("malformed data value: {token}"))?,
                    );
                }
                Ok(values)
            }
            Ok(reply) => Err(format!("unexpected data reply: {reply}")),
            Err(why) => Err(why),
        }
    }

    /// A timing-guarded effect on a resource the store does not fence: it is applied (and
    /// recorded) whatever the lock record says. The guards are the client's `is_valid`.
    pub async fn timing_act(&self, owner: u64, fence: u64, value: &str) -> Result<(), String> {
        let line = format!("A {KEY} {owner} {fence} {value}\n");
        match request(&self.addr, &line, self.timeout).await {
            Ok(reply) if reply == "OK" => Ok(()),
            Ok(reply) => Err(format!("unexpected reply: {reply}")),
            Err(why) => Err(why),
        }
    }
}

impl Store for TcpStore {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        let line = format!("R {key}\n");
        match request(&self.addr, &line, self.timeout).await {
            Ok(reply) if reply == "N" => Ok(None),
            Ok(reply) if reply.starts_with('R') => {
                let mut tokens = reply.split_whitespace();
                if tokens.next() != Some("R") {
                    return Err(StoreError::Fatal(format!("malformed read reply: {reply}")));
                }
                WireRecord::parse(&mut tokens)
                    .map(|record| Some(record.stored()))
                    .ok_or_else(|| StoreError::Fatal(format!("malformed record: {reply}")))
            }
            Ok(reply) => Err(StoreError::Fatal(format!("unexpected read reply: {reply}"))),
            // A read has no effect: a failed one is transient by definition.
            Err(why) => Err(StoreError::Transient(why)),
        }
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        let expect = expect
            .map(|version| version.to_string())
            .unwrap_or_else(|| "-".to_string());
        let mut record = String::new();
        WireRecord::from_stored(new).write(&mut record);
        let line = format!("C {key} {expect} {record}\n");
        match request(&self.addr, &line, self.timeout).await {
            Ok(reply) if reply == "OK" => CasOutcome::Ok,
            Ok(reply) if reply.starts_with("CONFLICT") => {
                let rest = reply["CONFLICT".len()..].trim();
                if rest == "N" || rest.is_empty() {
                    CasOutcome::Conflict(None)
                } else {
                    let mut tokens = rest.split_whitespace();
                    match tokens.next() {
                        Some("R") => match WireRecord::parse(&mut tokens) {
                            Some(record) => CasOutcome::Conflict(Some(record.stored())),
                            None => {
                                CasOutcome::Unknown(format!("malformed conflict record: {reply}"))
                            }
                        },
                        _ => CasOutcome::Unknown(format!("malformed conflict reply: {reply}")),
                    }
                }
            }
            Ok(reply) if reply.starts_with("FATAL") => CasOutcome::Fatal(reply),
            Ok(reply) => CasOutcome::Unknown(format!("unexpected write reply: {reply}")),
            // The write may have landed, now or later: only an Unknown is safe.
            Err(why) => CasOutcome::Unknown(why),
        }
    }
}
