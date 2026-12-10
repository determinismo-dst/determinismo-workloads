// SPDX-License-Identifier: MIT
//! A lease-client workload node: `store` serves the lock records, `client` runs the crate's
//! `LockClient` in sessions. Both report through determinismo's Rust SDK; the store asserts the
//! protocol's shape at every applied write, and the clients record their lease validity for the
//! run's final check.

mod client;
mod protocol;
mod store;

#[tokio::main(flavor = "multi_thread", worker_threads = 2)]
async fn main() {
    determinismo::set_assertion_events(determinismo::AssertionEvents::First);
    let role = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "client".to_string());
    match role.as_str() {
        "store" => store::run().await,
        "client" => client::run().await,
        other => {
            eprintln!("usage: lease-node store|client (not {other})");
            std::process::exit(2);
        }
    }
}
