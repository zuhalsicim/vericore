// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Split-virtqueue descriptor ring walk, DMA bounds, and MMIO BAR FFI handler.

use vericore::virtio::{
    run_adversarial_campaign, validate_request, walk_descriptor_chain, ChainError,
    CheckedMmioRegion, DescFlags, Descriptor, DmaRegion, VirtQueueRing,
};

use crate::domains::DomainCheck;
use crate::json::json_escape;

pub(crate) fn wasm_self_test_virtio() -> DomainCheck {
    let rep = run_adversarial_campaign(0x517C_C1B7_2722_0A95, 500);
    let mut total =
        rep.ring_wraparound_trials + rep.descriptor_chain_trials + rep.dma_overflow_trials;
    let mut ok = total == 1_500;

    if let (Some(ro_bar), Some(rw_bar)) = (
        CheckedMmioRegion::new(0x1000, 512, false),
        CheckedMmioRegion::from_size(4096, true),
    ) {
        for k in 0..32u64 {
            let len = ((k % 8) as u32) + 1;
            ok &= ro_bar.contains_access(0x1000 + k * 8, len, false);
            ok &= !ro_bar.contains_access(0x1000 + k * 8, len, true);
            ok &= !rw_bar.contains_access(u64::MAX - k, len.max(2) + (k as u32), true);
            total += 2;
        }
    } else {
        ok = false;
    }

    DomainCheck {
        domain: "virtio",
        rule_id: "VC103",
        rust_crate: "vericore-virtio",
        passed: ok && total == 1_564,
        checks: total,
        detail: format!(
            "1,564 adversarial ring/chain/DMA/MMIO trials ({} cyclic/OOB chains and {} bad DMAs rejected)",
            rep.chains_rejected, rep.dma_rejected
        ),
    }
}

fn parse_virtio_flags(raw: &str) -> Result<DescFlags, String> {
    let trimmed = raw.trim();
    if let Ok(bits) = trimmed.parse::<u16>() {
        return Ok(DescFlags::from_raw(bits));
    }
    let upper = trimmed.to_ascii_uppercase();
    if upper == "0" || upper == "NONE" || upper == "-" || upper.is_empty() {
        return Ok(DescFlags::from_raw(0));
    }
    let mut raw_bits = 0u16;
    for part in upper.split('|') {
        match part.trim() {
            "NEXT" | "F_NEXT" => raw_bits |= 1,
            "WRITE" | "F_WRITE" => raw_bits |= 2,
            "INDIRECT" | "F_INDIRECT" => raw_bits |= 4,
            "NONE" | "" => {}
            other => {
                return Err(format!(
                    "Unknown descriptor flag '{other}'. Use 0..7 or NEXT, WRITE, INDIRECT."
                ))
            }
        }
    }
    Ok(DescFlags::from_raw(raw_bits))
}

pub(crate) fn handle_virtio(args: &[&str]) -> Result<String, String> {
    let qsize_str = args.first().copied().unwrap_or("8").trim();
    let queue_size: usize = qsize_str
        .parse()
        .map_err(|_| format!("Invalid queue_size '{qsize_str}'."))?;
    if queue_size == 0 || queue_size > 256 {
        return Err("queue_size must be between 1 and 256 for interactive ring simulation.".into());
    }

    let head_str = args.get(1).copied().unwrap_or("0").trim();
    let head_idx: u16 = head_str
        .parse()
        .map_err(|_| format!("Invalid head_idx '{head_str}'."))?;

    let specs_str = args
        .get(2)
        .copied()
        .unwrap_or("64:NEXT:1,64:NEXT:2,64:NEXT:0,64:NONE:0");

    let region_base = 0x10_0000u64;
    let region_size = 4096u64;
    let dma_region = DmaRegion::new(region_base, 0x80_0000, region_size, true)
        .ok_or_else(|| "Failed to initialize DMA region".to_string())?;

    let mut table = vec![
        Descriptor {
            addr: region_base,
            len: 64,
            flags: DescFlags::from_raw(0),
            next: 0,
        };
        queue_size
    ];

    let entries: Vec<&str> = specs_str
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    if entries.is_empty() {
        return Err("Provide at least one descriptor spec 'len:flags:next'.".into());
    }
    if entries.len() > queue_size {
        return Err(format!(
            "Provided {} descriptors, which exceeds queue_size ({queue_size}).",
            entries.len()
        ));
    }

    for (idx, item) in entries.iter().enumerate() {
        let parts: Vec<&str> = item.split(':').map(str::trim).collect();
        if parts.len() != 3 {
            return Err(format!(
                "Invalid descriptor '{item}' at slot {idx}. Expected 'len:flags:next' (e.g. '64:NEXT:1' or '64:1:1')."
            ));
        }
        let len: u32 = parts[0]
            .parse()
            .map_err(|_| format!("Invalid descriptor length '{}' in '{item}'.", parts[0]))?;
        let flags = parse_virtio_flags(parts[1])?;
        let next: u16 = parts[2]
            .parse()
            .map_err(|_| format!("Invalid next index '{}' in '{item}'.", parts[2]))?;

        let slot_offset = (idx as u64).saturating_mul(64);
        table[idx] = Descriptor {
            addr: region_base.saturating_add(slot_offset),
            len,
            flags,
            next,
        };
    }

    // 1. Simulate unvalidated host ring walk (up to max_sim_hops = queue_size * 4, min 16)
    let max_sim_hops = (queue_size * 4).max(16);
    let mut naive_visited_order: Vec<usize> = Vec::new();
    let mut naive_oob_index: Option<usize> = None;
    let mut naive_infinite_loop = false;
    let mut naive_cur = usize::from(head_idx);
    let mut last_had_next = false;

    for _ in 0..max_sim_hops {
        if naive_cur >= queue_size {
            naive_oob_index = Some(naive_cur);
            last_had_next = false;
            break;
        }
        naive_visited_order.push(naive_cur);
        let d = table[naive_cur];
        if !d.flags.next {
            last_had_next = false;
            break;
        }
        last_had_next = true;
        naive_cur = usize::from(d.next);
    }
    if naive_oob_index.is_none() && last_had_next {
        if naive_cur >= queue_size {
            naive_oob_index = Some(naive_cur);
        } else {
            naive_infinite_loop = true;
        }
    }

    // 2. VeriCore VirtQueueRing power-of-two check + walk_descriptor_chain + DMA check
    let ring_valid = VirtQueueRing::new(queue_size).is_some();
    let walk_res = if ring_valid {
        walk_descriptor_chain(&table, head_idx)
    } else {
        Err(ChainError::ChainTooLong)
    };
    let dma_slices = if ring_valid {
        validate_request(&table, head_idx, &[dma_region])
    } else {
        None
    };

    let naive_trace_str = naive_visited_order
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(" -> ");

    let naive_summary = if let Some(oob) = naive_oob_index {
        format!(
            "Unvalidated walker indexed out-of-bounds slot {oob} (table length {queue_size}) after {} hop(s): [{naive_trace_str} -> {oob} (OOB)].",
            naive_visited_order.len()
        )
    } else if naive_infinite_loop {
        format!(
            "Unvalidated walker spun {max_sim_hops}+ hops without halting inside cyclic chain: [{naive_trace_str} ...]."
        )
    } else {
        format!(
            "Walked {} descriptor(s) [{naive_trace_str}] without hitting a cycle, though no fuel bound or DMA overflow guard was enforced.",
            naive_visited_order.len()
        )
    };

    let (ver_accepted, ver_verdict, ver_hops, ver_dma_ok, ver_summary) = if !ring_valid {
        (
            false,
            "InvalidQueueSizeNonPowerOfTwo".to_string(),
            0usize,
            false,
            format!(
                "VirtQueueRing::new({queue_size}) rejected non-power-of-two split virtqueue capacity before touching guest memory."
            ),
        )
    } else {
        match walk_res {
            Ok(chain) => {
                let chain_trace = chain
                    .iter()
                    .map(|v| v.index.to_string())
                    .collect::<Vec<_>>()
                    .join(" -> ");
                let dma_ok = dma_slices.is_some();
                let verdict = if dma_ok {
                    "ValidChainAndDma"
                } else {
                    "RejectedDmaOutOfBounds"
                };
                let summary = if dma_ok {
                    format!(
                        "Validated acyclic {}-descriptor chain [{chain_trace}] within fuel <= {queue_size} and translated all guest DMA slices inside [0x{:x}, 0x{:x}).",
                        chain.len(),
                        region_base,
                        region_base + region_size
                    )
                } else {
                    format!(
                        "Chain [{chain_trace}] is acyclic, but DmaRegion::translate_slice rejected a descriptor exceeding the 4096-byte registered guest DMA region."
                    )
                };
                (dma_ok, verdict.to_string(), chain.len(), dma_ok, summary)
            }
            Err(err) => {
                let err_name = format!("{err:?}");
                let summary = format!(
                    "walk_descriptor_chain halted deterministically within <= {queue_size} steps with Err({err_name}), preventing host I/O thread hang or OOB read."
                );
                (false, err_name, 0, false, summary)
            }
        }
    };

    Ok(format!(
        "{{\"ok\":true,\"command\":\"virtio\",\"queueSize\":{},\"ringPowerOfTwo\":{},\"headIdx\":{},\"naive\":{{\"infiniteLoop\":{},\"oobSlot\":{},\"hopsExecuted\":{},\"trace\":\"{}\",\"summary\":\"{}\"}},\"verified\":{{\"accepted\":{},\"verdict\":\"{}\",\"validatedHops\":{},\"dmaValid\":{},\"summary\":\"{}\"}}}}",
        queue_size,
        ring_valid,
        head_idx,
        naive_infinite_loop,
        naive_oob_index.map_or_else(|| "null".into(), |v| v.to_string()),
        naive_visited_order.len(),
        json_escape(&naive_trace_str),
        json_escape(&naive_summary),
        ver_accepted,
        json_escape(&ver_verdict),
        ver_hops,
        ver_dma_ok,
        json_escape(&ver_summary)
    ))
}
