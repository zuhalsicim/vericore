// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use vericore::gpu_alloc::{ResourceKind, SubAllocator};

#[test]
fn umbrella_gpu_alloc_granularity_isolation_and_drain_coalescing() {
    let mut sub = SubAllocator::new(65_536, 4096).expect("valid heap");
    let linear_a = sub
        .alloc(512, 256, ResourceKind::Linear)
        .expect("linear_a alloc");
    let optimal_b = sub
        .alloc(1024, 256, ResourceKind::Optimal)
        .expect("optimal_b alloc");
    let linear_c = sub
        .alloc(256, 64, ResourceKind::Linear)
        .expect("linear_c alloc");

    assert_eq!(linear_a.offset / 4096, 0);
    assert_ne!(
        linear_a.offset / 4096,
        optimal_b.offset / 4096,
        "Linear and Optimal resources must not share a 4096 B granularity page"
    );
    assert_ne!(optimal_b.offset / 4096, linear_c.offset / 4096);

    sub.free(optimal_b.handle).expect("free optimal_b");
    sub.free(linear_a.handle).expect("free linear_a");
    sub.free(linear_c.handle).expect("free linear_c");

    assert_eq!(sub.live_count(), 0);
    assert_eq!(sub.free_block_count(), 1);
    assert_eq!(sub.free_bytes(), 65_536);
}
