// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Zero-dependency throughput benchmark suite for VeriCore's hot verification kernels.
//!
//! Run full release benchmarks:
//!   `cargo run --release -p vericore --example bench_kernels`
//! Run fast CI smoke check:
//!   `cargo run --release -p vericore --example bench_kernels -- --smoke`

use std::env;
use std::hint::black_box;
use std::time::Instant;

use vericore::automata::{step_elementary, BitRow, RULE_30};
use vericore::cps::{parse_gram_matrix, verify_pd_ldlt, verify_psd_ldlt, LdltOutcome};
use vericore::crypto::barrett_reduce;
use vericore::gpu_alloc::{ResourceKind, SubAllocator};

struct BenchResult {
    kernel: &'static str,
    unit: &'static str,
    throughput: f64,
    elapsed_ms: f64,
    operations: u64,
}

fn bench_swar_rule30(steps: usize) -> BenchResult {
    const CELLS: usize = 4096;
    let mut curr = BitRow::deterministic_chaotic(CELLS, 0x517C_C1B7_2722_0A95);
    let mut next = BitRow::zeros(CELLS);

    let start = Instant::now();
    for _ in 0..steps {
        step_elementary(black_box(RULE_30), black_box(&curr), &mut next);
        std::mem::swap(&mut curr, &mut next);
    }
    let secs = start.elapsed().as_secs_f64().max(1.0e-9);
    black_box(curr.count_ones());

    let total_cells = (CELLS as u64) * (steps as u64);
    BenchResult {
        kernel: "automata::swar_rule30_4096",
        unit: "Gcells/s",
        throughput: (total_cells as f64) / secs / 1.0e9,
        elapsed_ms: secs * 1_000.0,
        operations: total_cells,
    }
}

fn bench_ml_kem_barrett(sweeps: usize) -> BenchResult {
    let start = Instant::now();
    let mut checksum: i64 = 0;
    for _ in 0..sweeps {
        for x in i16::MIN..=i16::MAX {
            checksum = checksum.wrapping_add(i64::from(barrett_reduce(black_box(x))));
        }
    }
    let secs = start.elapsed().as_secs_f64().max(1.0e-9);
    assert_ne!(black_box(checksum), i64::MIN);

    let total_ops = 65_536u64 * (sweeps as u64);
    BenchResult {
        kernel: "crypto::ml_kem_barrett_reduce",
        unit: "Mops/s",
        throughput: (total_ops as f64) / secs / 1.0e6,
        elapsed_ms: secs * 1_000.0,
        operations: total_ops,
    }
}

fn bench_gpu_suballoc(cycles: usize) -> BenchResult {
    const ARENA_BYTES: u64 = 4 * 1024 * 1024;
    const BATCH: usize = 32;
    let mut sub = SubAllocator::new(ARENA_BYTES, 4096).expect("valid arena");
    let mut handles = Vec::with_capacity(BATCH);

    let start = Instant::now();
    for c in 0..cycles {
        for idx in 0..BATCH {
            let kind = if (idx + c) % 2 == 0 {
                ResourceKind::Linear
            } else {
                ResourceKind::Optimal
            };
            let size = 256 + ((idx as u64) * 64);
            let a = sub
                .alloc(black_box(size), 256, black_box(kind))
                .expect("alloc");
            handles.push(a.handle);
        }
        while let Some(h) = handles.pop() {
            sub.free(black_box(h)).expect("free");
        }
    }
    let secs = start.elapsed().as_secs_f64().max(1.0e-9);
    assert_eq!(sub.free_block_count(), 1);
    assert_eq!(sub.free_bytes(), ARENA_BYTES);

    let total_ops = (cycles as u64) * (BATCH as u64) * 2;
    BenchResult {
        kernel: "gpu_alloc::granularity_alloc_free",
        unit: "ops/s",
        throughput: (total_ops as f64) / secs,
        elapsed_ms: secs * 1_000.0,
        operations: total_ops,
    }
}

fn bench_qrat_ldlt(iterations: usize) -> BenchResult {
    let pd_3x3 = parse_gram_matrix("4, 2, -2; 2, 5, 1; -2, 1, 6").expect("pd 3x3");
    let false_psd = parse_gram_matrix("1, 1; 1, 999999/1000000").expect("false psd");

    let start = Instant::now();
    let mut certified_count = 0usize;
    let mut refuted_count = 0usize;
    for _ in 0..iterations {
        if matches!(
            verify_pd_ldlt(black_box(&pd_3x3)).expect("pd"),
            LdltOutcome::Certified {
                strictly_positive_definite: true,
                ..
            }
        ) {
            certified_count += 1;
        }
        if matches!(
            verify_psd_ldlt(black_box(&false_psd)).expect("psd"),
            LdltOutcome::Refuted { .. }
        ) {
            refuted_count += 1;
        }
    }
    let secs = start.elapsed().as_secs_f64().max(1.0e-9);
    assert_eq!(certified_count, iterations);
    assert_eq!(refuted_count, iterations);

    let total_decomps = (iterations as u64) * 2;
    BenchResult {
        kernel: "cps::qrat_ldlt_gram_decompose",
        unit: "decomps/s",
        throughput: (total_decomps as f64) / secs,
        elapsed_ms: secs * 1_000.0,
        operations: total_decomps,
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let smoke = args.iter().any(|a| a == "--smoke");
    let json_mode = args.iter().any(|a| a == "--json");

    let (ca_steps, kem_sweeps, gpu_cycles, ldlt_iters) = if smoke {
        (8_000, 32, 400, 2_000)
    } else {
        (120_000, 512, 6_000, 25_000)
    };

    let results = [
        bench_swar_rule30(ca_steps),
        bench_ml_kem_barrett(kem_sweeps),
        bench_gpu_suballoc(gpu_cycles),
        bench_qrat_ldlt(ldlt_iters),
    ];

    for r in &results {
        assert!(r.throughput.is_finite() && r.throughput > 0.0);
    }

    if json_mode {
        println!("[");
        for (i, r) in results.iter().enumerate() {
            let comma = if i + 1 < results.len() { "," } else { "" };
            println!(
                "  {{ \"kernel\": \"{}\", \"throughput\": {:.3}, \"unit\": \"{}\", \"operations\": {}, \"elapsedMs\": {:.2} }}{comma}",
                r.kernel, r.throughput, r.unit, r.operations, r.elapsed_ms
            );
        }
        println!("]");
    } else {
        println!(
            "{:<35} {:>14} {:<10} {:>14} {:>10}",
            "KERNEL", "THROUGHPUT", "UNIT", "OPERATIONS", "TIME (ms)"
        );
        println!("{}", "-".repeat(88));
        for r in &results {
            println!(
                "{:<35} {:>14.2} {:<10} {:>14} {:>10.2}",
                r.kernel, r.throughput, r.unit, r.operations, r.elapsed_ms
            );
        }
    }
}
