// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Split-virtqueue wrapping 16-bit ring arithmetic, fuel-bounded descriptor-chain
//! cycle/OOB validator, and overflow-safe guest-physical DMA isolation mirroring
//! `L4VirtioVerify` and `kernkonzept/l4virtio`.

pub mod campaign;
pub mod dma_mmio;
pub mod ring;

pub use campaign::{run_adversarial_campaign, CampaignReport, SplitMix64};
pub use dma_mmio::{
    regions_disjoint, slice_in_host_dataspace, translate_client_desc, validate_request,
    CheckedMmioRegion, DmaRegion, HostSlice,
};
pub use ring::{
    walk_descriptor_chain, ChainError, DescFlags, Descriptor, ValidatedDesc, VirtQueueRing,
    VRING_DESC_F_INDIRECT, VRING_DESC_F_NEXT, VRING_DESC_F_WRITE,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ring_rejects_non_power_of_two_and_overruns_and_wraps_u16() {
        assert!(VirtQueueRing::new(0).is_none());
        assert!(VirtQueueRing::new(3).is_none());
        assert!(VirtQueueRing::new(65_537).is_none());

        let mut ring = VirtQueueRing::new(256).expect("power of two");
        ring.avail_idx = 65_534;
        ring.last_avail_idx = 65_534;
        ring.driver_enqueue(5);
        assert_eq!(ring.avail_idx, 3);
        assert_eq!(ring.pending_count(), 5);
        assert!(ring.pending_within_capacity());

        assert_eq!(ring.host_consume_one(), Some(254));
        assert_eq!(ring.host_consume_one(), Some(255));
        assert_eq!(ring.host_consume_one(), Some(0));
        assert_eq!(ring.pending_count(), 2);

        // Untrusted guest advancing avail_idx by > queue_size is rejected on consume.
        ring.driver_enqueue(300);
        assert!(!ring.pending_within_capacity());
        assert_eq!(ring.host_consume_one(), None);
    }

    #[test]
    fn dma_region_contains_slice_blocks_u64_wraparound_and_straddling() {
        assert!(DmaRegion::new(u64::MAX - 15, 0x1000, 64, true).is_none());

        let r = DmaRegion::new(0x10_0000, 0x80_0000, 4096, false).expect("valid region");
        assert!(r.contains_slice(0x10_0000, 4096));
        assert!(r.contains_slice(0x10_0000 + 4096, 0));
        assert!(!r.contains_slice(0x10_0000 + 4096 - 15, 16));
        assert!(!r.contains_slice(u64::MAX - 7, 32));
        assert!(r.translate_slice(0x10_0000, 64, true).is_none());
        assert_eq!(
            r.translate_slice(0x10_0010, 64, false),
            Some(HostSlice {
                host_start: 0x80_0010,
                len: 64
            })
        );
    }

    #[test]
    fn adversarial_campaign_3000_trials_clean() {
        let rep = run_adversarial_campaign(0x517C_C1B7_2722_0A95, 1_000);
        assert_eq!(rep.ring_wraparound_trials, 1_000);
        assert_eq!(rep.descriptor_chain_trials, 1_000);
        assert_eq!(rep.dma_overflow_trials, 1_000);
        assert!(rep.chains_rejected > 800);
        assert!(rep.dma_rejected > 600);
    }

    #[test]
    fn explicit_two_cycle_and_lasso_cycle_detection() {
        let next_flag = DescFlags::from_raw(VRING_DESC_F_NEXT);
        let end_flag = DescFlags::from_raw(0);

        // 2-cycle: 0 -> 1 -> 0 inside an 8-descriptor ring
        let mut two_cycle = [Descriptor {
            addr: 0x1000,
            len: 64,
            flags: end_flag,
            next: 0,
        }; 8];
        two_cycle[0].flags = next_flag;
        two_cycle[0].next = 1;
        two_cycle[1].flags = next_flag;
        two_cycle[1].next = 0;
        assert_eq!(
            walk_descriptor_chain(&two_cycle, 0),
            Err(ChainError::CycleDetected)
        );

        // Lasso cycle: 0 -> 1 -> 2 -> 1 inside an 8-descriptor ring
        let mut lasso = two_cycle;
        lasso[1].next = 2;
        lasso[2].flags = next_flag;
        lasso[2].next = 1;
        assert_eq!(
            walk_descriptor_chain(&lasso, 0),
            Err(ChainError::CycleDetected)
        );
    }

    #[test]
    fn checked_mmio_region_blocks_u64_wraparound_oob_and_readonly_writes() {
        assert!(CheckedMmioRegion::new(0, 0, true).is_none());
        assert!(CheckedMmioRegion::new(u64::MAX - 7, 16, true).is_none());

        let ro_bar = CheckedMmioRegion::new(0x1000, 256, false).expect("valid ro BAR");
        assert!(ro_bar.contains_access(0x1000, 4, false));
        assert!(ro_bar.contains_access(0x10FC, 4, false));
        assert!(!ro_bar.contains_access(0x10FD, 4, false));
        assert!(!ro_bar.contains_access(0x1000, 0, false));
        assert!(!ro_bar.contains_access(0x0FFC, 8, false));
        assert!(!ro_bar.contains_access(0x1000, 4, true));
        assert!(!ro_bar.contains_access(u64::MAX - 3, 8, false));
        assert!(!ro_bar.contains_access(u64::MAX, 1, false));

        let rw_bar = CheckedMmioRegion::from_size(4096, true).expect("valid rw BAR");
        assert!(rw_bar.contains_access(0, 8, true));
        assert!(rw_bar.contains_access(4088, 8, true));
        assert!(!rw_bar.contains_access(4089, 8, true));
        assert!(!rw_bar.contains_access(u64::MAX - 1, 4, true));
    }
}
