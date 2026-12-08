//! Unstable, not part of the public API: it may change in any release (see the crate docs).
//!
//! Counting allocator with call-site attribution (TASK-218), behind the `alloc-profile` feature.
//!
//! Install it in a binary or example with
//! `#[global_allocator] static A: pellet::alloc_profile::Profiler = pellet::alloc_profile::Profiler;`
//! then call [`report`] at the end. Every allocation is counted (calls and bytes). Every
//! `SAMPLE_EVERY`th allocation also records its call stack (instruction pointers), and the report
//! resolves the most frequent stacks to function names, scaled back up by the sampling period.
//! Build with `CARGO_PROFILE_RELEASE_DEBUG=line-tables-only` so frames resolve to source lines.
//! Not for production: the sampled path takes a lock and walks the stack.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::Mutex;

/// One allocation in this many has its stack recorded.
const SAMPLE_EVERY: u64 = 64;
const MAX_FRAMES: usize = 48;

static CALLS: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);
static REALLOCS: AtomicU64 = AtomicU64::new(0);
/// Call stack (instruction pointers) to (samples, bytes).
type Stacks = HashMap<Vec<usize>, (u64, u64)>;
static SAMPLES: Mutex<Option<Stacks>> = Mutex::new(None);

thread_local! {
    static BUSY: Cell<bool> = const { Cell::new(false) };
}

/// The allocator: forwards to the system allocator, counting and sampling.
pub struct Profiler;

fn sample(size: usize) {
    // Re-entrancy guard: recording allocates (the map, the key vector).
    let Ok(already) = BUSY.try_with(|b| b.replace(true)) else {
        return;
    };
    if already {
        return;
    }
    let mut frames = Vec::with_capacity(MAX_FRAMES);
    // SAFETY: only IPs are kept, no symbol resolution; the walk is guarded against re-entry above.
    unsafe {
        backtrace::trace_unsynchronized(|f| {
            frames.push(f.ip() as usize);
            frames.len() < MAX_FRAMES
        });
    }
    if let Ok(mut g) = SAMPLES.lock() {
        let e = g
            .get_or_insert_with(HashMap::new)
            .entry(frames)
            .or_insert((0, 0));
        e.0 += 1;
        e.1 += size as u64;
    }
    let _ = BUSY.try_with(|b| b.set(false));
}

// SAFETY: forwards every operation to `System` unchanged; the bookkeeping never touches the block.
unsafe impl GlobalAlloc for Profiler {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let n = CALLS.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size() as u64, Relaxed);
        if n.is_multiple_of(SAMPLE_EVERY) {
            sample(layout.size());
        }
        System.alloc(layout)
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let n = CALLS.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size() as u64, Relaxed);
        if n.is_multiple_of(SAMPLE_EVERY) {
            sample(layout.size());
        }
        System.alloc_zeroed(layout)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let n = REALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(new_size as u64, Relaxed);
        if n.is_multiple_of(SAMPLE_EVERY) {
            sample(new_size);
        }
        System.realloc(ptr, layout, new_size)
    }
}

/// Totals so far: (allocation calls, reallocation calls, bytes requested).
pub fn totals() -> (u64, u64, u64) {
    (
        CALLS.load(Relaxed),
        REALLOCS.load(Relaxed),
        BYTES.load(Relaxed),
    )
}

/// First frame of the stack that is in pellet code (or in a named inner frame), as `function (file:line)`.
fn label(ip: usize, skip: &[&str]) -> Vec<String> {
    let mut out = Vec::new();
    backtrace::resolve(ip as *mut _, |s| {
        let name = s.name().map(|n| n.to_string()).unwrap_or_default();
        if skip.iter().any(|k| name.contains(k)) {
            return;
        }
        let loc = match (s.filename(), s.lineno()) {
            (Some(f), Some(l)) => format!(
                " ({}:{l})",
                f.file_name().and_then(|x| x.to_str()).unwrap_or("?")
            ),
            _ => String::new(),
        };
        out.push(format!("{name}{loc}"));
    });
    out
}

/// Prints the totals and the `top` most frequent sampled call stacks (sampled counts scaled by the
/// sampling period) to stderr: first by the innermost non-allocator frame (the "leaf"), then by the
/// innermost frame inside `pellet::` (the "owner"), then the `top` full stacks trimmed to `depth`
/// frames.
pub fn report(top: usize, depth: usize) {
    let (calls, reallocs, bytes) = totals();
    eprintln!(
        "alloc-profile: {calls} allocations, {reallocs} reallocations, {:.2} GB requested",
        bytes as f64 / 1e9
    );
    let samples = SAMPLES.lock().unwrap().take().unwrap_or_default();
    // Stop sampling while the report allocates.
    let _ = BUSY.try_with(|b| b.set(true));
    let skip = [
        "alloc_profile",
        "backtrace::",
        "trace (libunwind",
        "alloc (alloc.rs",
        "alloc_impl",
        "allocate (alloc.rs",
        "box_new_uninit",
        "(boxed.rs",
        "(alloc.rs",
        "alloc::alloc::",
        "__rust_alloc",
        "__rust_realloc",
        "__rustc",
        "alloc::raw_vec",
        "RawVec",
        "finish_grow",
        "reserve",
        "do_reserve_and_handle",
        "grow_one",
        "grow_amortized",
        "Layout",
    ];
    let mut by_leaf: HashMap<String, (u64, u64)> = HashMap::new();
    let mut by_owner: HashMap<String, (u64, u64)> = HashMap::new();
    let mut by_stack: HashMap<String, (u64, u64)> = HashMap::new();
    for (ips, (n, b)) in &samples {
        let mut frames: Vec<String> = Vec::new();
        for ip in ips {
            frames.extend(label(*ip - 1, &["alloc_profile", "backtrace::"]));
        }
        let leaf = frames
            .iter()
            .find(|f| !skip.iter().any(|k| f.contains(k)))
            .cloned()
            .unwrap_or_else(|| "?".into());
        let owner = frames
            .iter()
            .find(|f| f.contains("pellet::") && !skip.iter().any(|k| f.contains(k)))
            .cloned()
            .unwrap_or_else(|| "(no pellet frame)".into());
        let trimmed: Vec<_> = frames
            .iter()
            .filter(|f| !skip.iter().any(|k| f.contains(k)))
            .take(depth)
            .cloned()
            .collect();
        for (map, key) in [
            (&mut by_leaf, leaf),
            (&mut by_owner, owner),
            (&mut by_stack, trimmed.join("\n      <- ")),
        ] {
            let e = map.entry(key).or_insert((0, 0));
            e.0 += n;
            e.1 += b;
        }
    }
    let print = |title: &str, map: HashMap<String, (u64, u64)>| {
        let total: u64 = map.values().map(|v| v.0).sum();
        let mut v: Vec<_> = map.into_iter().collect();
        v.sort_by_key(|e| std::cmp::Reverse(e.1 .0));
        eprintln!("\n== {title} (estimated allocations, estimated MB, % of sampled)");
        for (k, (n, b)) in v.into_iter().take(top) {
            eprintln!(
                "{:>12} {:>9.1} {:>5.1}%  {k}",
                n * SAMPLE_EVERY,
                (b * SAMPLE_EVERY) as f64 / 1e6,
                100.0 * n as f64 / total.max(1) as f64
            );
        }
    };
    print("by innermost non-allocator frame", by_leaf);
    print("by innermost pellet frame", by_owner);
    print("by stack", by_stack);
}

/// [`report`] with `top` and `depth` from the environment variables `ALLOC_TOP` (default 25) and
/// `ALLOC_DEPTH` (default 8).
pub fn report_from_env() {
    let var = |name: &str, default| {
        std::env::var(name)
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(default)
    };
    report(var("ALLOC_TOP", 25), var("ALLOC_DEPTH", 8));
}
