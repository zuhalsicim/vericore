// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Vulkan `bufferImageGranularity` GPU sub-allocator FFI handler.

use std::fmt::Write as _;

use vericore::gpu_alloc::{
    checked_align_up, is_on_same_page, page_index, run_stress_campaign, ResourceKind, SubAllocator,
};

use crate::domains::DomainCheck;
use crate::json::json_escape;

pub(crate) fn wasm_self_test_gpu_alloc() -> DomainCheck {
    let capacity = 2 * 1024 * 1024;
    let summary = run_stress_campaign(capacity, 4096, 2_000, 0x2026_1219);
    let ok = summary.final_free_blocks == 1 && summary.final_free_bytes == capacity;

    DomainCheck {
        domain: "gpu-alloc",
        rule_id: "VC102",
        rust_crate: "vericore-gpu-alloc",
        passed: ok,
        checks: summary.total_ops + summary.free_ops,
        detail: format!(
            "2,000-op bufferImageGranularity churn ({} allocs) drained to 1 block of {} bytes",
            summary.alloc_successes, summary.final_free_bytes
        ),
    }
}

struct GpuReqSpec {
    kind: ResourceKind,
    size: u64,
    align: u64,
}

fn parse_gpu_specs(raw: &str) -> Result<Vec<GpuReqSpec>, String> {
    let mut specs = Vec::new();
    for item in raw.split(',') {
        let token = item.trim();
        if token.is_empty() {
            continue;
        }
        let parts: Vec<&str> = token.split(':').map(str::trim).collect();
        if parts.len() < 2 || parts.len() > 3 {
            return Err(format!(
                "Invalid allocation spec '{token}'. Expected 'linear:2048' or 'optimal:2048:256'."
            ));
        }
        let kind = match parts[0].to_ascii_lowercase().as_str() {
            "linear" | "lin" | "buffer" | "buf" => ResourceKind::Linear,
            "optimal" | "opt" | "image" | "img" => ResourceKind::Optimal,
            other => {
                return Err(format!(
                    "Unknown resource kind '{other}' in '{token}'. Expected 'linear' or 'optimal'."
                ))
            }
        };
        let size: u64 = parts[1]
            .parse()
            .map_err(|_| format!("Invalid byte size '{}' in '{token}'.", parts[1]))?;
        if size == 0 || size > 64 * 1024 * 1024 {
            return Err(format!(
                "Size {size} in '{token}' must be between 1 and 67108864 bytes."
            ));
        }
        let align: u64 = if parts.len() == 3 {
            parts[2]
                .parse()
                .map_err(|_| format!("Invalid alignment '{}' in '{token}'.", parts[2]))?
        } else {
            256
        };
        if align == 0 || !align.is_power_of_two() || align > (1u64 << 24) {
            return Err(format!(
                "Alignment {align} in '{token}' must be a power of two between 1 and 16777216 bytes."
            ));
        }
        specs.push(GpuReqSpec { kind, size, align });
    }
    if specs.is_empty() {
        return Err(
            "Provide at least one allocation spec such as 'linear:2048,optimal:2048'.".into(),
        );
    }
    if specs.len() > 24 {
        return Err("Maximum 24 allocation specs per interactive simulation.".into());
    }
    Ok(specs)
}

fn kind_label(k: ResourceKind) -> &'static str {
    match k {
        ResourceKind::Linear => "linear",
        ResourceKind::Optimal => "optimal",
    }
}

pub(crate) fn handle_gpu_alloc(args: &[&str]) -> Result<String, String> {
    let gran_str = args.first().copied().unwrap_or("4096").trim();
    let granularity: u64 = gran_str
        .parse()
        .map_err(|_| format!("Invalid granularity '{gran_str}'. Expected 1024, 4096, or 65536."))?;
    if granularity == 0 || !granularity.is_power_of_two() || granularity > (1u64 << 20) {
        return Err(format!(
            "Granularity {granularity} must be a power of two between 1 and 1048576 bytes (e.g. 1024, 4096, or 65536)."
        ));
    }

    let guard_str = args.get(1).copied().unwrap_or("1").trim();
    let guard_enabled = match guard_str {
        "1" | "true" | "on" | "yes" => true,
        "0" | "false" | "off" | "no" => false,
        other => return Err(format!("Invalid guard flag '{other}'. Expected 0 or 1.")),
    };

    let spec_str = args
        .get(2)
        .copied()
        .unwrap_or("linear:2048,optimal:2048,linear:4096,optimal:8192");
    let specs = parse_gpu_specs(spec_str)?;

    let total_requested = specs
        .iter()
        .try_fold(0u64, |acc, s| {
            s.size
                .checked_add(granularity)
                .and_then(|v| v.checked_add(s.align))
                .and_then(|v| acc.checked_add(v))
        })
        .ok_or_else(|| "Requested allocation sizes overflowed 64-bit arena bounds.".to_string())?;
    let arena_capacity = total_requested
        .checked_mul(2)
        .map(|v| v.max(1024 * 1024))
        .and_then(u64::checked_next_power_of_two)
        .ok_or_else(|| {
            "Requested arena capacity overflowed 64-bit power-of-two bounds.".to_string()
        })?;

    // 1. Naive bump/byte-alignment simulation ignoring bufferImageGranularity
    let mut naive_cursor = 0u64;
    let mut naive_placements: Vec<(ResourceKind, u64, u64, u64, u64, bool)> =
        Vec::with_capacity(specs.len());
    let mut naive_conflicts = 0usize;

    for sp in &specs {
        let off = checked_align_up(naive_cursor, sp.align)
            .map_err(|e| format!("Naive alignment error: {e:?}"))?;
        let start_page = page_index(off, granularity);
        let end_page = page_index(off + sp.size - 1, granularity);
        let conflict = naive_placements
            .iter()
            .any(|&(pk, po, ps, p_spg, p_epg, _)| {
                pk.conflicts_with(sp.kind)
                    && (p_spg <= end_page && start_page <= p_epg
                        || is_on_same_page(po, ps, off, granularity).unwrap_or(false))
            });
        if conflict {
            naive_conflicts += 1;
        }
        naive_placements.push((sp.kind, off, sp.size, start_page, end_page, conflict));
        naive_cursor = off + sp.size;
    }

    // 2. VeriCore SubAllocator with effective granularity (`granularity` when guard=1, `1` when guard=0)
    let effective_granularity = if guard_enabled { granularity } else { 1 };
    let mut sub = SubAllocator::new(arena_capacity, effective_granularity)
        .map_err(|e| format!("SubAllocator init failed: {e:?}"))?;

    let mut handles = Vec::with_capacity(specs.len());
    let mut verified_placements: Vec<(ResourceKind, u64, u64, u64, u64, bool)> =
        Vec::with_capacity(specs.len());
    let mut verified_hw_conflicts = 0usize;

    for sp in &specs {
        let alloc = sub
            .alloc(sp.size, sp.align, sp.kind)
            .map_err(|e| format!("SubAllocator alloc failed: {e:?}"))?;
        let start_page = page_index(alloc.offset, granularity);
        let end_page = page_index(alloc.offset + alloc.size - 1, granularity);
        let hw_conflict = verified_placements
            .iter()
            .any(|&(pk, _, _, p_spg, p_epg, _)| {
                pk.conflicts_with(sp.kind) && p_spg <= end_page && start_page <= p_epg
            });
        if hw_conflict {
            verified_hw_conflicts += 1;
        }
        handles.push(alloc.handle);
        verified_placements.push((
            alloc.kind,
            alloc.offset,
            alloc.size,
            start_page,
            end_page,
            hw_conflict,
        ));
    }

    let invariants_before_drain = sub.verify_invariants().is_ok();
    for h in handles.into_iter().rev() {
        sub.free(h)
            .map_err(|e| format!("SubAllocator free failed: {e:?}"))?;
    }
    let invariants_after_drain = sub.verify_invariants().is_ok();
    let final_free_blocks = sub.free_block_count();
    let final_free_bytes = sub.free_bytes();

    let mut naive_json_arr = String::from("[");
    for (i, &(kind, off, sz, spg, epg, conflict)) in naive_placements.iter().enumerate() {
        if i > 0 {
            naive_json_arr.push(',');
        }
        let _ = write!(
            naive_json_arr,
            "{{\"index\":{},\"kind\":\"{}\",\"offset\":{},\"size\":{},\"startPage\":{},\"endPage\":{},\"pageConflict\":{}}}",
            i,
            kind_label(kind),
            off,
            sz,
            spg,
            epg,
            conflict
        );
    }
    naive_json_arr.push(']');

    let mut ver_json_arr = String::from("[");
    for (i, &(kind, off, sz, spg, epg, conflict)) in verified_placements.iter().enumerate() {
        if i > 0 {
            ver_json_arr.push(',');
        }
        let _ = write!(
            ver_json_arr,
            "{{\"index\":{},\"kind\":\"{}\",\"offset\":{},\"size\":{},\"startPage\":{},\"endPage\":{},\"pageConflict\":{}}}",
            i,
            kind_label(kind),
            off,
            sz,
            spg,
            epg,
            conflict
        );
    }
    ver_json_arr.push(']');

    let naive_summary = if naive_conflicts > 0 {
        format!(
            "Byte-only alignment produced {naive_conflicts} linear/optimal aliasing conflict(s) across {granularity}-byte Vulkan pages."
        )
    } else {
        format!(
            "No adjacent linear/optimal page collisions occurred for these exact sizes under {granularity}-byte pages."
        )
    };

    let verified_summary = if guard_enabled {
        format!(
            "SubAllocator enforced {granularity}-byte bufferImageGranularity ({verified_hw_conflicts} page conflicts), verified heap invariants, and coalesced back to {final_free_blocks} block ({final_free_bytes} B) on drain."
        )
    } else {
        format!(
            "Granularity guard disabled (guard = 0): SubAllocator ran with 1-byte granularity ({verified_hw_conflicts} hardware page conflicts on {granularity}-byte pages) and coalesced to {final_free_blocks} block on drain."
        )
    };

    Ok(format!(
        "{{\"ok\":true,\"command\":\"gpu_alloc\",\"arenaCapacity\":{},\"granularity\":{},\"guardEnabled\":{},\"naive\":{{\"pageConflicts\":{},\"allocations\":{},\"summary\":\"{}\"}},\"verified\":{{\"pageConflicts\":{},\"invariantsOk\":{},\"coalescedFreeBlocks\":{},\"coalescedFreeBytes\":{},\"allocations\":{},\"summary\":\"{}\"}}}}",
        arena_capacity,
        granularity,
        guard_enabled,
        naive_conflicts,
        naive_json_arr,
        json_escape(&naive_summary),
        verified_hw_conflicts,
        invariants_before_drain && invariants_after_drain,
        final_free_blocks,
        final_free_bytes,
        ver_json_arr,
        json_escape(&verified_summary)
    ))
}
