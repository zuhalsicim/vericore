// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use vericore::virtio::{
    walk_descriptor_chain, ChainError, CheckedMmioRegion, DescFlags, Descriptor, DmaRegion,
    VirtQueueRing, VRING_DESC_F_NEXT,
};

#[test]
fn umbrella_virtio_cycle_detection_ring_wrap_and_overflow_safe_mmio() {
    let mut cyclic = [Descriptor {
        addr: 0x10_0000,
        len: 512,
        flags: DescFlags::from_raw(0),
        next: 0,
    }; 8];
    cyclic[0].flags = DescFlags::from_raw(VRING_DESC_F_NEXT);
    cyclic[0].next = 1;
    cyclic[1].flags = DescFlags::from_raw(VRING_DESC_F_NEXT);
    cyclic[1].next = 0;
    assert_eq!(
        walk_descriptor_chain(&cyclic, 0),
        Err(ChainError::CycleDetected)
    );

    let dma = DmaRegion::new(0x10_0000, 0x40_0000, 4096, true).expect("valid dma");
    assert!(dma.contains_slice(0x10_0000, 4096));
    assert!(!dma.contains_slice(u64::MAX - 7, 16));

    let mmio = CheckedMmioRegion::new(0x2000, 256, false).expect("valid mmio");
    assert!(mmio.contains_access(0x2000, 4, false));
    assert!(!mmio.contains_access(0x2000, 4, true));
    assert!(!mmio.contains_access(u64::MAX - 3, 8, false));

    let mut ring = VirtQueueRing::new(256).expect("power-of-two queue");
    ring.avail_idx = u16::MAX;
    ring.last_avail_idx = u16::MAX.wrapping_sub(2);
    assert_eq!(ring.pending_count(), 2);
    assert!(ring.pending_within_capacity());
}
