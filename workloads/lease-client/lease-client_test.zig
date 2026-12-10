// SPDX-License-Identifier: MIT
//! lease-client (github.com/marcbrooker/lease-client at 91b4325), a lease-based distributed lock
//! client for DynamoDB and DSQL, under determinismo: a linearizable lock store on one node, real
//! `LockClient`s on three others, contending for one key in short sessions (acquire, hold with
//! fenced and timing-guarded acts, then release or abandon). Faults are determinismo's: process
//! pauses, restarts, stops, isolates and partitions, degraded links, CPU throttling, interleaved
//! threads. Each node's clock rate error is one of -1%, 0, +1%, within the configuration's bound
//! (A1).
//!
//! What is checked, over a timeline:
//! - **P1, by validity interval.** The clients record every state change's validity interval
//!   from the crate's test-hook observer (its own `is_valid` window). No two sessions of the key
//!   are both valid at once, with clocks within the configured rate error. This is checked by the
//!   final command from the records file.
//! - **P2, P3 at the store.** Every applied write's version moves by one, its fence never
//!   decreases, an acquisition claims the next version as its fence, and a heartbeat or release
//!   stays in its session; every fenced write's fence is not from the future, names one owner,
//!   and applied fenced writes keep a non-decreasing fence order. The store asserts each as it
//!   applies it; the final command reads the store's log for the run's counts and checks the
//!   fence order again.
//! - **Exercised paths (`sometimes`).** A client acquired the lock, a fenced write applied, was
//!   rejected and had an unknown outcome, an acquisition took over an unreleased record, a
//!   conditional write applied after its client's timeout (the ambiguity `Unknown` exists for),
//!   a lease was released, abandoned, and an acquire gave up before its wait ran out.
//!
//! The store holds back one write in twenty past the clients' request timeout before applying it:
//! the reply is lost while the write lands, or the write lands after its client moved on, which
//! the real network's partitions and degradations also do.
//!
//!   determinismo explore ... --program zig-out/bin/lease-client-test --scenario lock \
//!     --memory-mib 2048 --timeline 180s
const std = @import("std");
const sdk = @import("determinismo");

const Nodes = struct { store: sdk.Node, c1: sdk.Node, c2: sdk.Node, c3: sdk.Node };
const System = sdk.System(Nodes);

const store_port = 7100;
const control_port = 7101;
const records_directory = "/opt/determinismo/records/";
const validity_path = records_directory ++ "lease-validity.jsonl";
const store_log_path = records_directory ++ "lease-store.jsonl";

const coverage: sdk.schema.Coverage = .{
    // The workload's node and the crate under test, as the Dockerfile builds them.
    .include = &.{ "/src/app/", "/src/lease-client/crates/" },
};

const no_faults: sdk.schema.Faults = .{
    .pause = false,
    .isolate = false,
    .partition = false,
    .restart = false,
    .crash = false,
    .partial_persistence = false,
    .sync_stall = false,
    .wipe = false,
    .outage = false,
    .stop = false,
    .disk = false,
    .disk_lost_writes = false,
    .new_address = false,
    .names_follow_liveness = false,
    .degrade = false,
    .runner_links = false,
    .throttle = false,
    .clock_skew = false,
    .process_pause = false,
    .interleave = false,
    .process_kill = false,
    .signals = false,
    .syscall_errors = false,
    .file_errors = false,
    .pods = false,
};

const client_faults: sdk.schema.Faults = .{
    // What a client process can meet: frozen, killed and started again, stopped gracefully, cut
    // off or delayed from the store, slowed down, its threads rescheduled. Not wiped (it keeps
    // nothing) and not part of outages (at most one client is down at a time).
    .pause = true,
    .isolate = true,
    .partition = true,
    .restart = true,
    .crash = false,
    .partial_persistence = false,
    .sync_stall = false,
    .wipe = false,
    .outage = false,
    .stop = true,
    .disk = false,
    .disk_lost_writes = false,
    .new_address = false,
    .names_follow_liveness = false,
    .degrade = true,
    .runner_links = true,
    .throttle = true,
    .clock_skew = false,
    .process_pause = true,
    .interleave = true,
    .process_kill = false,
    .signals = false,
    .syscall_errors = false,
    .file_errors = false,
    .pods = false,
};

pub fn main(init: std.process.Init) !void {
    return System.main(init, .{
        .describe = describe,
        .scenarios = .{ .lock = lock_scenario },
        .checks = .{
            // The protected list: the fenced appends and the clients' reads, as an Elle
            // list-append history. The lock's own properties (P1-P4) are checked directly;
            // this checks the data behind the lock for a linearizable history.
            .elle = sdk.elle.check(.{
                .consistency = "strict-serializable",
                .message = "Elle finds no anomaly in the protected list's history",
            }),
        },
    });
}

fn describe(d: *System.Describe) !void {
    const profile = try d.profile("default");
    // The store is the timeline's fixed point: it is never faulted. A client's nodes are where
    // the system under test meets its faults.
    profile.node(.store, .{
        .build = .{ .context = "workloads/lease-client", .dockerfile = "Dockerfile" },
        .coverage = coverage,
        .command = &.{"store"},
        .ready = .{ .tcp = store_port },
        .faults = no_faults,
    });
    profile.node(.c1, client_spec());
    profile.node(.c2, client_spec());
    profile.node(.c3, client_spec());
}

fn client_spec() System.Spec {
    return .{
        .build = .{ .context = "workloads/lease-client", .dockerfile = "Dockerfile" },
        .coverage = coverage,
        .command = &.{"client"},
        .ready = .{ .tcp = control_port },
        .after = &.{.store},
        .faults = client_faults,
    };
}

fn lock_scenario(s: *System.Scenario) void {
    // Stretches of faults and quiet, each up to five seconds: sessions that can finish, leases
    // that can be stolen, and recoveries that can be seen.
    s.pacing = .{ .active_ms_max = 5_000, .quiet_ms_max = 5_000 };
    // At least two clients up: the third is the one a fault takes.
    s.nodes_down_max = 1;
    s.ending_ms_max = 120_000;
    // The one driver returns before the timeline's length (the clients keep working until the
    // final command quiesces them): its command completes, and the final check runs.
    s.setup("ready", ready);
    s.singleton_driver("drive", drive);
    s.workload("drive");
    s.finally("verify", verify);
}

fn ready(context: *System.Context) !void {
    return sdk.retry(120, 500, ready_try, .{context});
}

fn ready_try(context: *System.Context) !void {
    var store_buffer: [64]u8 = undefined;
    const pong = try sdk.tcp.request_line_with(context.nodes.store.address, store_port, "P\n", &store_buffer, .{ .timeout_ms = 1_000 });
    if (!std.mem.eql(u8, pong, "PONG")) return error.NotReady;
    inline for (.{ &context.nodes.c1, &context.nodes.c2, &context.nodes.c3 }) |node| {
        var buffer: [64]u8 = undefined;
        const reply = try sdk.tcp.request_line_with(node.address_now(), control_port, "ping\n", &buffer, .{ .timeout_ms = 1_000 });
        if (!std.mem.eql(u8, reply, "pong")) return error.NotReady;
    }
}

/// The timeline's driving length, from the platform's command line (`det.timeline_ms=`, explore's
/// --timeline); a default when it is absent.
fn timeline_ms(arena: std.mem.Allocator) u64 {
    const text = sdk.file_read(arena, sdk.cmdline_path()) catch "";
    var words = std.mem.tokenizeAny(u8, text, " \n");
    while (words.next()) |word| {
        if (std.mem.startsWith(u8, word, "det.timeline_ms=")) {
            const ms = std.fmt.parseInt(u64, word["det.timeline_ms=".len..], 10) catch 0;
            if (ms > 0) return ms;
        }
    }
    return 180_000;
}

/// The one driver: start the clients (again, for one restarted meanwhile) and keep the driver
/// phase going until just before the timeline's length, then return. The clients keep running;
/// the final command quiesces them. Returning lets the composer see its command completed, where
/// a driver killed at the length leaves that reachable property unreached.
fn drive(context: *System.Context) !void {
    const arena = context.init.arena.allocator();
    const total_ms = timeline_ms(arena);
    const window_ms = if (total_ms > 40_000) total_ms - 20_000 else total_ms / 2;
    const seconds = @max(@as(u64, 1), window_ms / 1_000);
    var elapsed: u64 = 0;
    while (elapsed < seconds) : (elapsed += 1) {
        inline for (.{ &context.nodes.c1, &context.nodes.c2, &context.nodes.c3 }) |node| {
            var buffer: [64]u8 = undefined;
            _ = sdk.tcp.request_line_with(node.address_now(), control_port, "start\n", &buffer, .{ .timeout_ms = 500 }) catch {};
        }
        sdk.sleep_ms(1_000);
    }
}

/// Quiesce the clients, ask the store to check what it saw, then check the whole timeline's
/// records: P1 by validity interval, and the store log's counts and fence order.
fn verify(context: *System.Context) !void {
    const arena = context.init.arena.allocator();
    inline for (.{ &context.nodes.c1, &context.nodes.c2, &context.nodes.c3 }) |node| {
        var buffer: [64]u8 = undefined;
        if (node.running()) {
            const reply = sdk.tcp.request_line_with(node.address_now(), control_port, "quiesce\n", &buffer, .{ .timeout_ms = 20_000 }) catch "";
            if (!std.mem.eql(u8, reply, "ok")) {
                node.kill() catch {};
            }
        } else {
            node.kill() catch {};
        }
    }
    // A late write's apply (at most 520 ms after it was sent) lands before the store's check.
    sdk.sleep_ms(3_000);

    var store_buffer: [512]u8 = undefined;
    const reply = sdk.tcp.request_line_with(context.nodes.store.address, store_port, "VERIFY\n", &store_buffer, .{ .timeout_ms = 30_000 }) catch "";
    sdk.always(std.mem.startsWith(u8, reply, "OK"), "the store answers the final check", .{ .reply = clip(reply) });
    sdk.event("lease_store_summary", .{ .reply = clip(reply) });

    const validity = sdk.file_read(arena, validity_path) catch |err| blk: {
        sdk.always(false, "the validity records are readable", .{ .@"error" = @errorName(err) });
        break :blk "";
    };
    sdk.always(true, "the validity records are readable", .{});
    verify_validity(arena, validity) catch |err| {
        sdk.always(false, "the validity records are readable", .{ .@"error" = @errorName(err) });
    };
    const store_log = sdk.file_read(arena, store_log_path) catch |err| blk: {
        sdk.always(false, "the store's log is readable", .{ .@"error" = @errorName(err) });
        break :blk "";
    };
    sdk.always(true, "the store's log is readable", .{});
    verify_store_log(arena, store_log) catch |err| {
        sdk.always(false, "the store's log is readable", .{ .@"error" = @errorName(err) });
    };
}

const ValidityReport = struct {
    owner: u64,
    fence: u64,
    at: u64,
    until: ?u64,
    releasing: bool,
};

const Interval = struct {
    owner: u64,
    fence: u64,
    from: u64,
    until: u64,
};

fn same_session(a: ValidityReport, b: ValidityReport) bool {
    return a.owner == b.owner and a.fence == b.fence;
}

fn parse_validity(line: []const u8) ?ValidityReport {
    var fields = std.mem.tokenizeScalar(u8, line, ' ');
    if (!std.mem.eql(u8, fields.next() orelse return null, "V")) return null;
    if (!std.mem.eql(u8, fields.next() orelse return null, "the-lock")) return null;
    const owner = std.fmt.parseInt(u64, fields.next() orelse return null, 10) catch return null;
    const fence = std.fmt.parseInt(u64, fields.next() orelse return null, 10) catch return null;
    const at = std.fmt.parseInt(u64, fields.next() orelse return null, 10) catch return null;
    const until_text = fields.next() orelse return null;
    const until = if (std.mem.eql(u8, until_text, "-"))
        null
    else
        std.fmt.parseInt(u64, until_text, 10) catch return null;
    const releasing = (std.fmt.parseInt(u8, fields.next() orelse return null, 10) catch return null) != 0;
    if (fields.next() != null) return null;
    return .{ .owner = owner, .fence = fence, .at = at, .until = until, .releasing = releasing };
}

/// Reconstructs each session's validity intervals from the observer's reports (as the crate's
/// simulation oracle does) and checks that no two sessions' intervals overlap. A lease's last
/// report before its process died ends at its own `until`; an explicit invalidation closes it at
/// the report's moment.
fn verify_validity(arena: std.mem.Allocator, text: []const u8) !void {
    var reports: std.ArrayList(ValidityReport) = .empty;
    var malformed: ?[]const u8 = null;
    var lines = std.mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |line| {
        if (line.len == 0) continue;
        const report = parse_validity(line) orelse {
            if (malformed == null) malformed = line;
            continue;
        };
        try reports.append(arena, report);
    }
    std.mem.sort(ValidityReport, reports.items, {}, struct {
        fn less(_: void, a: ValidityReport, b: ValidityReport) bool {
            if (a.owner != b.owner) return a.owner < b.owner;
            if (a.fence != b.fence) return a.fence < b.fence;
            return a.at < b.at;
        }
    }.less);

    var intervals: std.ArrayList(Interval) = .empty;
    var start: usize = 0;
    while (start < reports.items.len) {
        var end = start + 1;
        while (end < reports.items.len and same_session(reports.items[start], reports.items[end])) : (end += 1) {}
        var open: ?Interval = null;
        var released_at: ?u64 = null;
        for (reports.items[start..end]) |report| {
            if (released_at != null) continue;
            if (open) |*interval| {
                if (report.at >= interval.until) {
                    try intervals.append(arena, interval.*);
                    open = null;
                }
            }
            if (report.until) |until| {
                if (until > report.at) {
                    if (open) |*interval| {
                        interval.until = @max(interval.until, until);
                    } else {
                        open = .{ .owner = report.owner, .fence = report.fence, .from = report.at, .until = until };
                    }
                } else if (open) |*interval| {
                    interval.until = @min(interval.until, report.at);
                    try intervals.append(arena, interval.*);
                    open = null;
                }
            } else if (open) |*interval| {
                interval.until = @min(interval.until, report.at);
                try intervals.append(arena, interval.*);
                open = null;
            }
            if (report.releasing) {
                if (open) |*interval| {
                    interval.until = @min(interval.until, report.at);
                    if (interval.until > interval.from) try intervals.append(arena, interval.*);
                }
                open = null;
                released_at = report.at;
            }
        }
        if (open) |interval| try intervals.append(arena, interval);
        start = end;
    }

    var overlap_a: ?Interval = null;
    var overlap_b: ?Interval = null;
    outer: for (0..intervals.items.len) |i| {
        for (intervals.items[i + 1 ..]) |b| {
            const a = intervals.items[i];
            if (a.owner == b.owner and a.fence == b.fence) continue;
            if (a.from < b.until and b.from < a.until) {
                overlap_a = a;
                overlap_b = b;
                break :outer;
            }
        }
    }
    if (overlap_a) |a| {
        const b = overlap_b.?;
        sdk.always(false, "two sessions' leases are never both valid at once", .{
            .a_owner = a.owner,
            .a_fence = a.fence,
            .a_from = a.from,
            .a_until = a.until,
            .b_owner = b.owner,
            .b_fence = b.fence,
            .b_from = b.from,
            .b_until = b.until,
        });
    } else {
        // The no-overlap case is evaluated, not just left to a failure branch: a passing hunt
        // must show this property reached, not merely unreached.
        sdk.always(true, "two sessions' leases are never both valid at once", .{
            .reports = reports.items.len,
            .intervals = intervals.items.len,
        });
    }
    sdk.always(malformed == null, "each validity record is well formed", .{ .line = clip(malformed orelse "") });
    sdk.event("lease_validity_summary", .{ .reports = reports.items.len, .intervals = intervals.items.len });
}

/// Counts the store's log and checks what is safe per line: a fence is never above the version
/// that names it, an acquisition is not released, and each key's writes and fenced writes keep a
/// non-decreasing fence. The protocol's shape at each step (a version moves by one, a session
/// keeps its owner and fence) is asserted by the store as it applies the write; the log is the
/// whole timeline's record for the report, and the final check's non-vacuity.
fn verify_store_log(arena: std.mem.Allocator, text: []const u8) !void {
    var write_fence: std.StringHashMap(u64) = .init(arena);
    var resource_fence: std.StringHashMap(u64) = .init(arena);
    var leases: std.StringHashMap(u64) = .init(arena);
    var writes: u64 = 0;
    var fenced: u64 = 0;
    var acts: u64 = 0;
    var malformed: ?[]const u8 = null;
    var known_kind = true;

    var lines = std.mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |line| {
        if (line.len == 0) continue;
        var fields = std.mem.tokenizeScalar(u8, line, ' ');
        const tag = fields.next() orelse continue;
        if (std.mem.eql(u8, tag, "W")) {
            const key = fields.next() orelse {
                if (malformed == null) malformed = line;
                continue;
            };
            const version = std.fmt.parseInt(u64, fields.next() orelse "", 10) catch {
                if (malformed == null) malformed = line;
                continue;
            };
            const fence = std.fmt.parseInt(u64, fields.next() orelse "", 10) catch {
                if (malformed == null) malformed = line;
                continue;
            };
            _ = fields.next(); // owner
            const released = (std.fmt.parseInt(u8, fields.next() orelse "", 10) catch {
                if (malformed == null) malformed = line;
                continue;
            }) != 0;
            _ = std.fmt.parseInt(u64, fields.next() orelse "", 10) catch {
                if (malformed == null) malformed = line;
                continue;
            }; // writer
            const lease_ms = std.fmt.parseInt(u64, fields.next() orelse "", 10) catch {
                if (malformed == null) malformed = line;
                continue;
            };
            writes += 1;
            sdk.always(fence <= version, "a record's fence is never above its version", .{
                .key = key,
                .fence = fence,
                .version = version,
            });
            sdk.always(fence != version or !released, "an acquisition is not released", .{
                .key = key,
                .fence = fence,
                .version = version,
            });
            if (write_fence.get(key)) |previous_fence| {
                sdk.always(fence >= previous_fence, "the stored fence never decreases", .{
                    .key = key,
                    .fence = fence,
                    .previous_fence = previous_fence,
                });
                try write_fence.put(key, @max(previous_fence, fence));
            } else {
                try write_fence.put(key, fence);
            }
            if (leases.get(key)) |expected| {
                sdk.always(expected == lease_ms, "every write of a lock carries the same lease", .{
                    .key = key,
                    .lease_ms = lease_ms,
                    .expected_lease_ms = expected,
                });
            } else {
                try leases.put(key, lease_ms);
            }
        } else if (std.mem.eql(u8, tag, "F")) {
            const key = fields.next() orelse {
                if (malformed == null) malformed = line;
                continue;
            };
            const fence = std.fmt.parseInt(u64, fields.next() orelse "", 10) catch {
                if (malformed == null) malformed = line;
                continue;
            };
            _ = fields.next(); // owner
            _ = fields.next(); // value
            fenced += 1;
            if (resource_fence.get(key)) |previous_fence| {
                sdk.always(fence >= previous_fence, "fenced writes apply in fence order", .{
                    .key = key,
                    .fence = fence,
                    .previous_fence = previous_fence,
                });
                try resource_fence.put(key, @max(previous_fence, fence));
            } else {
                try resource_fence.put(key, fence);
            }
        } else if (std.mem.eql(u8, tag, "A")) {
            acts += 1;
        } else {
            known_kind = false;
        }
    }

    sdk.always(malformed == null, "each store write record is well formed", .{ .line = clip(malformed orelse "") });
    sdk.always(known_kind, "each store record has a known kind", .{ .line = clip(malformed orelse "") });
    sdk.event("lease_store_log_summary", .{
        .writes = writes,
        .fenced = fenced,
        .acts = acts,
    });
}

fn clip(text: []const u8) []const u8 {
    return text[0..@min(text.len, 200)];
}
