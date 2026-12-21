// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Deterministic adversarial split-virtqueue ring, descriptor chain, and DMA test campaign.

use crate::dma_mmio::{slice_in_host_dataspace, DmaRegion};
use crate::ring::{walk_descriptor_chain, ChainError, DescFlags, Descriptor, VirtQueueRing};

/// Deterministic `SplitMix64` PRNG for reproducible adversarial virtio trials.
#[derive(Clone, Copy, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }

    pub fn next_u16(&mut self) -> u16 {
        (self.next_u64() >> 48) as u16
    }

    pub fn range_usize(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        (self.next_u64() % (upper as u64)) as usize
    }
}

/// Summary of a deterministic adversarial virtio validation campaign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CampaignReport {
    pub ring_wraparound_trials: usize,
    pub descriptor_chain_trials: usize,
    pub dma_overflow_trials: usize,
    pub chains_accepted: usize,
    pub chains_rejected: usize,
    pub dma_accepted: usize,
    pub dma_rejected: usize,
}

/// Run a deterministic adversarial validation campaign across ring wraparound, cyclic/OOB
/// descriptor chains, and `u64::MAX` DMA wraparound boundaries.
#[must_use]
pub fn run_adversarial_campaign(seed: u64, trials_per_category: usize) -> CampaignReport {
    let mut rng = SplitMix64::new(seed);
    let mut report = CampaignReport {
        ring_wraparound_trials: 0,
        descriptor_chain_trials: 0,
        dma_overflow_trials: 0,
        chains_accepted: 0,
        chains_rejected: 0,
        dma_accepted: 0,
        dma_rejected: 0,
    };

    for trial in 0..trials_per_category {
        let exp = (trial % 17) as u32;
        let qsize = 1usize << exp;
        let mut ring = VirtQueueRing::new(qsize).expect("power-of-two queue size");

        let base = if trial.is_multiple_of(2) {
            u16::MAX.wrapping_sub(rng.next_u16() % 32)
        } else {
            rng.next_u16()
        };
        ring.avail_idx = base;
        ring.last_avail_idx = base;
        ring.used_idx = base;

        let max_batch = qsize.min(64) as u16;
        let batch = (rng.next_u16() % max_batch).saturating_add(1);
        ring.driver_enqueue(batch);
        assert_eq!(ring.pending_count(), batch);
        assert!(ring.pending_within_capacity());

        for expected_rem in (0..batch).rev() {
            let expected_slot = ring.slot_index(ring.last_avail_idx);
            assert_eq!(ring.slot_mask(ring.last_avail_idx), expected_slot);
            let consumed = ring.host_consume_one().expect("pending descriptor");
            assert_eq!(consumed, expected_slot);
            assert_eq!(ring.pending_count(), expected_rem);
            let used_slot = ring.host_finish_one();
            assert!(used_slot < qsize);
        }
        assert_eq!(ring.pending_count(), 0);
        assert!(ring.host_consume_one().is_none());
        report.ring_wraparound_trials += 1;
    }

    for trial in 0..trials_per_category {
        let qsize = 1usize << ((trial % 6) + 2);
        let mut table = vec![
            Descriptor {
                addr: 0x1000,
                len: 64,
                flags: DescFlags::from_raw(0),
                next: 0,
            };
            qsize
        ];

        let mode = trial % 6;
        let head: u16 = match mode {
            0 => {
                let h = rng.range_usize(qsize) as u16;
                table[usize::from(h)].flags.next = true;
                table[usize::from(h)].next = h;
                h
            }
            1 => {
                let cycle_len = (rng.range_usize(qsize - 1) + 2).min(qsize);
                for (i, desc) in table.iter_mut().enumerate().take(cycle_len) {
                    desc.flags.next = true;
                    desc.next = ((i + 1) % cycle_len) as u16;
                }
                0
            }
            2 => (qsize + rng.range_usize(128)) as u16,
            3 => {
                let prefix = rng.range_usize(qsize.min(8));
                for (i, desc) in table.iter_mut().enumerate().take(prefix + 1) {
                    desc.flags.next = true;
                    desc.next = if i == prefix {
                        (qsize + rng.range_usize(64)) as u16
                    } else {
                        (i + 1) as u16
                    };
                }
                0
            }
            4 => {
                let h = rng.range_usize(qsize) as u16;
                table[usize::from(h)].flags.indirect = true;
                h
            }
            _ => {
                for desc in &mut table {
                    desc.flags = DescFlags::from_raw(rng.next_u16() & 0x0003);
                    desc.next = (rng.next_u16() as usize % (qsize + 2)) as u16;
                }
                (rng.next_u16() as usize % (qsize + 2)) as u16
            }
        };

        match walk_descriptor_chain(&table, head) {
            Ok(chain) => {
                assert_eq!(mode, 5);
                assert!(!chain.is_empty() && chain.len() <= qsize);
                let mut seen = vec![false; qsize];
                for entry in &chain {
                    assert!(entry.index < qsize && !seen[entry.index]);
                    seen[entry.index] = true;
                }
                report.chains_accepted += 1;
            }
            Err(err) => {
                match mode {
                    0 => assert_eq!(err, ChainError::CycleDetected),
                    1 => assert!(matches!(
                        err,
                        ChainError::CycleDetected | ChainError::ChainTooLong
                    )),
                    2 => assert_eq!(err, ChainError::HeadOutOfBounds),
                    3 => assert_eq!(err, ChainError::NextOutOfBounds),
                    4 => assert_eq!(err, ChainError::IndirectUnsupported),
                    _ => {}
                }
                report.chains_rejected += 1;
            }
        }
        report.descriptor_chain_trials += 1;
    }

    for trial in 0..trials_per_category {
        let writable = !trial.is_multiple_of(3);
        let ds_size = u64::from(rng.next_u32() % 0x10_0000) + 4096;
        let guest_base = (rng.next_u64() & 0x0000_FFFF_FFFF_F000).max(0x1000);
        let host_base = (rng.next_u64() & 0x0000_FFFF_FFFF_F000).max(0x1000);
        let region =
            DmaRegion::new(guest_base, host_base, ds_size, writable).expect("well-formed region");

        let (addr, len, need_write, expect_accept) = match trial % 6 {
            0 => (u64::MAX - 15, 64u32, false, false),
            1 => {
                let len = (rng.next_u32() % 4096).saturating_add(16);
                (u64::MAX - u64::from(len / 2), len, false, false)
            }
            2 => (guest_base - 1, 16u32, false, false),
            3 => {
                let len = 64u32;
                (guest_base + ds_size - u64::from(len) + 1, len, false, false)
            }
            4 => {
                let len = (rng.next_u32() % 2048).saturating_add(1);
                let off = rng.next_u64() % (ds_size - u64::from(len) + 1);
                (guest_base + off, len, true, writable)
            }
            _ => {
                let len = (rng.next_u32() % 2048).saturating_add(1);
                let off = rng.next_u64() % (ds_size - u64::from(len) + 1);
                (guest_base + off, len, false, true)
            }
        };

        let translated = region.translate_slice(addr, len, need_write);
        assert_eq!(translated.is_some(), expect_accept);
        if let Some(slice) = translated {
            assert!(region.contains_slice(addr, len));
            assert!(slice_in_host_dataspace(&slice, &region));
            report.dma_accepted += 1;
        } else {
            report.dma_rejected += 1;
        }
        report.dma_overflow_trials += 1;
    }

    report
}
