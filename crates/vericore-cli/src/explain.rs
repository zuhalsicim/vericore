//! Plain-English domain explanations pairing real-world system failures, constructive
//! Lean 4.36.0 theorems, and minimal 5-line safe Rust snippets (`vericore explain`).

use std::fmt::Write as _;

use crate::json_escape;

/// Output format for `vericore explain`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExplainFormat {
    Markdown,
    Json,
}

/// Plain-English explanation record for one proof-carrying VeriCore domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DomainExplanation {
    pub id: &'static str,
    pub rule_id: &'static str,
    pub title: &'static str,
    pub rust_module: &'static str,
    pub rust_crate: &'static str,
    pub lean_files: &'static [&'static str],
    pub key_theorems: &'static [&'static str],
    pub real_world_bug: &'static str,
    pub what_lean_proves: &'static str,
    pub safe_rust_usage: &'static str,
}

/// Complete plain-English explanations for all 8 verified domains.
pub const EXPLANATIONS: [DomainExplanation; 8] = [
    DomainExplanation {
        id: "crypto",
        rule_id: "VC101",
        title: "Constant-Time Secret Primitives and ML-KEM Modular Arithmetic",
        rust_module: "vericore::crypto",
        rust_crate: "vericore-crypto",
        lean_files: &[
            "lean/LibcruxVerify/Secrets.lean",
            "lean/LibcruxVerify/MlKemArithmetic.lean",
        ],
        key_theorems: &[
            "LibcruxVerify.Secrets.ctMask32_spec",
            "LibcruxVerify.Secrets.isAllZeroSlice_eq_one_iff",
            "LibcruxVerify.MlKemArithmetic.barrettQuotient_mul_Q_panic_free_iff",
            "LibcruxVerify.MlKemArithmetic.barrettReduceElement_tight_bounds",
            "LibcruxVerify.MlKemArithmetic.montgomeryMultiplyFeByFer_spec",
        ],
        real_world_bug: "Ordinary byte-slice checks such as `slice.iter().all(|&b| b == 0)` stop on the first nonzero byte, leaking secret prefix lengths through execution timing. In post-quantum ML-KEM (`q = 3329`), naive signed 16-bit Barrett reduction also overflows `i16` when `|x| > 31625` because `quotient * 3329` reaches `33290`.",
        what_lean_proves: "Bit-vector proofs verify that branchless masks, conditional swaps, and bitwise-OR slice folds inspect every element without data-dependent branches and return `1` if and only if every bit is zero. Arithmetic theorems prove that wrapping two's-complement Barrett reduction maps all 65,536 `i16` inputs into `[-1664, 1664]` while preserving exact congruence modulo `3329`, and pin down the exact `|x| <= 31625` checked `i16` boundary.",
        safe_rust_usage: "use vericore::crypto::{barrett_reduce, ct_is_all_zero_slice, ct_select_u64};\n\
let all_zero = ct_is_all_zero_slice(&[0u8; 32]);\n\
let chosen = ct_select_u64(0xAAAA, 0x5555, 0);\n\
let reduced = barrett_reduce(32_000);\n\
assert_eq!((all_zero, chosen, reduced), (1, 0xAAAA, -1290));",
    },
    DomainExplanation {
        id: "gpu-alloc",
        rule_id: "VC102",
        title: "Vulkan GPU Sub-Allocation and Page Granularity Isolation",
        rust_module: "vericore::gpu_alloc",
        rust_crate: "vericore-gpu-alloc",
        lean_files: &[
            "lean/GpuSuballocVerify/Alignment.lean",
            "lean/GpuSuballocVerify/Granularity.lean",
            "lean/GpuSuballocVerify/FreeList.lean",
        ],
        key_theorems: &[
            "GpuSuballocVerify.alignUp_minimal",
            "GpuSuballocVerify.resolveGranularityOffset_separates_conflict",
            "GpuSuballocVerify.Heap.alloc_valid",
            "GpuSuballocVerify.Heap.freeBlock_strictlySeparated",
            "GpuSuballocVerify.ValidHeap.drain_coalesces_to_single_block",
        ],
        real_world_bug: "A GPU sub-allocator that only aligns offsets to each resource's byte alignment can place a linear buffer and an optimal-tiled image on the same `bufferImageGranularity` page (often 4096 bytes), corrupting tiled pixel data on real GPUs. Off-by-one splits or missed merges in free-list coalescing also leak arena capacity over long frame loops.",
        what_lean_proves: "The Lean proofs verify that upward power-of-two alignment never wraps 64-bit offsets, conflicting `Linear` and `Optimal` neighbors never share a `bufferImageGranularity` page, live and free ranges remain pairwise disjoint and conserve total arena bytes, and freeing all live handles coalesces the arena back to a single free block of full capacity.",
        safe_rust_usage: "use vericore::gpu_alloc::{ResourceKind, SubAllocator};\n\
let mut gpu = SubAllocator::new(65_536, 4096).unwrap();\n\
let buf = gpu.alloc(100, 16, ResourceKind::Linear).unwrap();\n\
let img = gpu.alloc(128, 64, ResourceKind::Optimal).unwrap();\n\
assert_eq!((buf.offset, img.offset), (0, 4096));",
    },
    DomainExplanation {
        id: "virtio",
        rule_id: "VC103",
        title: "Split-Virtqueue Ring Arithmetic, Cycle Detection, and DMA Bounds",
        rust_module: "vericore::virtio",
        rust_crate: "vericore-virtio",
        lean_files: &[
            "lean/L4VirtioVerify/RingMath.lean",
            "lean/L4VirtioVerify/DescriptorChain.lean",
            "lean/L4VirtioVerify/DmaIsolation.lean",
        ],
        key_theorems: &[
            "L4VirtioVerify.RingMath.pendingCount_wraparound_boundary",
            "L4VirtioVerify.DescriptorChain.walkChain_rejects_any_cycle",
            "L4VirtioVerify.DmaIsolation.checkedDmaRegion_rejects_wraparound",
            "L4VirtioVerify.DmaIsolation.cross_client_non_interference",
        ],
        real_world_bug: "An untrusted guest VM shares virtqueue memory directly with the host device model. A malicious guest can write a cyclic `next` pointer chain to hang the host thread in an infinite loop, or submit `addr = u64::MAX - 15` with `len = 64` so a naive `addr + len <= region_end` check wraps past zero and passes.",
        what_lean_proves: "The proofs verify 16-bit modular ring index wraparound across `65535 -> 0`, guarantee that fuel-bounded descriptor walking visits at most `queue_size` unique entries and rejects every self-loop, lasso cycle, or out-of-bounds index, and prove that subtraction-form DMA range checks prevent `u64` wraparound and cross-client memory access.",
        safe_rust_usage: "use vericore::virtio::{ChainError, DescFlags, Descriptor, DmaRegion, walk_descriptor_chain};\n\
let dma = DmaRegion::new(0x10_0000, 0x80_0000, 4096, false).unwrap();\n\
assert!(!dma.contains_slice(u64::MAX - 15, 64));\n\
let ring = [Descriptor { addr: 0x10_0000, len: 64, flags: DescFlags::from_raw(1), next: 0 }; 4];\n\
assert_eq!(walk_descriptor_chain(&ring, 0), Err(ChainError::CycleDetected));",
    },
    DomainExplanation {
        id: "prob",
        rule_id: "VC104",
        title: "Exact Rational Probability Intervals and Frechet-Boole Consistency",
        rust_module: "vericore::prob",
        rust_crate: "vericore-prob",
        lean_files: &[
            "lean/ProbConsistencyGuard/Rational.lean",
            "lean/ProbConsistencyGuard/Distribution.lean",
            "lean/ProbConsistencyGuard/Bounds.lean",
            "lean/ProbConsistencyGuard/Propagation.lean",
        ],
        key_theorems: &[
            "ProbConsistencyGuard.naive_independence_pitfall",
            "ProbConsistencyGuard.frechet_and_sound",
            "ProbConsistencyGuard.frechet_or_sound",
            "ProbConsistencyGuard.propagate_sound",
            "ProbConsistencyGuard.inconsistency_refutation_sound",
        ],
        real_world_bug: "Risk and reliability pipelines often multiply marginal probabilities `P(A) * P(B)` without knowing whether events are independent, severely underestimating correlated failures, or combine probability bounds from separate services that cannot coexist in any valid joint probability distribution while IEEE-754 float rounding hides narrow contradictions.",
        what_lean_proves: "Starting from finite sample-space distributions over exact rationals, Lean proves that Frechet-Boole conjunction, disjunction, complement, conditional, and total-probability interval rules contain every valid joint distribution without independence assumptions, and that an empty derived interval (`lo > hi`) is a sound proof that no joint distribution can satisfy all modules.",
        safe_rust_usage: "use vericore::prob::{frechet_conjunction, ProbInterval, Rational};\n\
let p_a = ProbInterval::new(Rational::parse(\"0.85\").unwrap(), Rational::ONE).unwrap();\n\
let p_b = ProbInterval::new(Rational::parse(\"0.85\").unwrap(), Rational::ONE).unwrap();\n\
let joint = frechet_conjunction(p_a, p_b).unwrap();\n\
assert_eq!(joint.lo(), Rational::parse(\"0.70\").unwrap());",
    },
    DomainExplanation {
        id: "storage",
        rule_id: "VC105",
        title: "Transactional OCC Writeback and Distributed Saga Log Recovery",
        rust_module: "vericore::storage",
        rust_crate: "vericore-storage",
        lean_files: &[
            "lean/ClawVMVerify/Writeback.lean",
            "lean/ClawVMVerify/Selector.lean",
            "lean/StenoAudit.lean",
        ],
        key_theorems: &[
            "ClawVMVerify.clawvm_inv4_batch_toctou_counterexample",
            "ClawVMVerify.commitBatchSafe_preserves_inv4",
            "ClawVMVerify.selective_clear_preserves_rejected_dirty",
            "ClawVMVerify.applyFrontierSteps_budget_safe",
            "StenoAudit.unwinding_monotone",
            "StenoAudit.recovery_active_or_stuck_child_requires_succeeded_parent",
        ],
        real_world_bug: "In batched optimistic storage engines, validating all staged writes up front and committing them without re-checking versions allows a second write in the same batch to overwrite the first, and clearing all batch dirty bits wipes out pages whose writes were rejected. In distributed saga coordinators, out-of-order crash logs can violate rollback invariants if unwinding transitions are not monotonic.",
        what_lean_proves: "For `ClawVM`, Lean exhibits the batch TOCTOU counterexample and proves that commit-time OCC re-validation, hard-pin synchronization, selective dirty-bit clearing, and frontier budget upgrades preserve all writeback invariants. For `Steno`, Lean proves that valid node event traces have length at most 4, rank sorting preserves valid replay, unwinding is monotonic through `UndoFailed`, and crash recovery enforces parent-child DAG invariants.",
        safe_rust_usage: "use vericore::storage::{commit_batch_safe, stage_entry, JournalState, WritebackEntry, WritebackOp};\n\
let mut st = JournalState::new();\n\
st.set_committed_version(0, 1);\n\
let e1 = stage_entry(&mut st, WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10));\n\
let e2 = stage_entry(&mut st, WritebackEntry::new_staged(2, 0, WritebackOp::SetWithVersion, 1, 11));\n\
let _ = commit_batch_safe(&mut st, &[e1, e2]); // page 10 cleared, rejected page 11 stays dirty",
    },
    DomainExplanation {
        id: "sql",
        rule_id: "VC106",
        title: "SQL Three-Valued Logic Rewrite Gates and Row-Level Security",
        rust_module: "vericore::sql",
        rust_crate: "vericore-sql",
        lean_files: &["lean/SqlRewriteGuard.lean"],
        key_theorems: &[
            "SqlRewriteGuard.not_in_rewrite_unsound",
            "SqlRewriteGuard.not_in_rewrite_sound_when_not_null",
            "SqlRewriteGuard.or_injection_breaks_naive_where",
            "SqlRewriteGuard.rls_tenant_isolation_sound",
        ],
        real_world_bug: "Query optimizers and LLM SQL rewriters often rewrite `WHERE x NOT IN (SELECT y FROM t)` into `WHERE NOT EXISTS (SELECT 1 FROM t WHERE y = x)`. When `t` contains even one `NULL` row, `NOT IN` evaluates to Kleene `Unknown` and returns zero rows, whereas `NOT EXISTS` ignores the `NULL` comparison and returns rows silently. Naive `WHERE` string concatenation also allows `OR 1=1` predicates to bypass tenant filters.",
        what_lean_proves: "Lean formalizes Kleene strong three-valued logic (`True`, `False`, `Unknown`), proves the `[Some 2, None]` counterexample breaking unguarded `NOT IN` to `NOT EXISTS` rewrites, proves exact equivalence when participating columns carry verified `NOT NULL` and integer-affinity schema guarantees, and proves that outer `AND` Row-Level Security conjunction prevents cross-tenant row leakage for every three-valued user predicate.",
        safe_rust_usage: "use vericore::sql::{check_not_in_to_not_exists_soundness, sql_not_exists, sql_not_in, Val3};\n\
assert!(!check_not_in_to_not_exists_soundness(false, true));\n\
let subquery = [Some(2), None];\n\
assert_eq!(sql_not_in(Some(1), &subquery), Val3::Unknown);\n\
assert_eq!(sql_not_exists(Some(1), &subquery), Val3::True);",
    },
    DomainExplanation {
        id: "automata",
        rule_id: "VC107",
        title: "Reversible Cellular Automata, Causal Light Cones, and Landauer Bounds",
        rust_module: "vericore::automata",
        rust_crate: "vericore-automata",
        lean_files: &[
            "lean/Finitum/Causality.lean",
            "lean/Finitum/Conservation.lean",
            "lean/Finitum/Landauer.lean",
            "lean/Finitum/Precision.lean",
        ],
        key_theorems: &[
            "Finitum.Causality.finite_causal_light_cone",
            "Finitum.Conservation.rca_time_reversal_bijective",
            "Finitum.Conservation.hppBlock_conserves_popcount",
            "Finitum.Landauer.finite_compression_collision",
            "Finitum.Precision.shifted_recenter_lossless",
        ],
        real_world_bug: "Discrete physical simulations that suffer subtle bit loss, boundary wrap bugs, or irreversible state collisions still look plausible on macroscopic plots because coarse entropy increases either way, silently violating microscopic reversibility and particle conservation.",
        what_lean_proves: "The `Finitum` library proves that radius-1 cellular automata obey a strict `c <= 1` causal light cone, second-order Fredkin/Takesue automata and 2D Margolus HPP block lattice gases are exact bijections conserving particle count and momentum with zero information erasure, and any non-injective state compression incurs collisions subject to Landauer heat dissipation bounds.",
        safe_rust_usage: "use vericore::automata::HppGas;\n\
let initial = HppGas::chamber_expansion(32, 32, 0x2026);\n\
let mut gas = initial.clone();\n\
gas.evolve_forward(40);\n\
gas.evolve_backward(40);\n\
assert_eq!(gas.hamming_distance(&initial), 0);",
    },
    DomainExplanation {
        id: "circuit",
        rule_id: "VC108",
        title: "Pre-Unroll 3-Qubit Quantum and Reversible Circuit Cancellation",
        rust_module: "vericore::circuit",
        rust_crate: "vericore-circuit",
        lean_files: &["lean/CircuitVerify.lean"],
        key_theorems: &[
            "CircuitVerify.applyGate_involutive",
            "CircuitVerify.disjointWires_commute",
            "CircuitVerify.evalCircuit_cancelAdjacentInverses",
            "CircuitVerify.cswap_decompose_ccx_sound",
            "CircuitVerify.stage_order_ccx_general",
        ],
        real_world_bug: "In quantum transpilers (such as the pipeline fixed in `Qiskit/qiskit#17753`), unrolling 3-qubit Toffoli (`CCX`) or Fredkin (`CSWAP`) gates into 15+ single- and two-qubit Clifford+T gates before running inverse cancellation hides adjacent or disjoint-wire commuting 3-qubit self-inverse pairs, inflating circuit depth and gate error.",
        what_lean_proves: "Lean proves that every well-formed `X`, `CX`, `SWAP`, `CCX`, and `CSWAP` gate is a strict involution on computational-basis states (while exhibiting an ill-formed `CX(w, w)` counterexample), proves that gates on disjoint wire masks commute, and proves that cancelling adjacent and commuting self-inverse gates before 3-qubit unrolling preserves exact circuit semantics while strictly reducing or preserving gate count.",
        safe_rust_usage: "use vericore::circuit::{cancel_self_inverse_pass, circuits_truth_table_equivalent, Gate};\n\
let raw = [Gate::Ccx(0, 1, 2), Gate::X(5), Gate::Ccx(1, 0, 2)];\n\
let opt = cancel_self_inverse_pass(&raw);\n\
assert_eq!(opt, vec![Gate::X(5)]);\n\
assert!(circuits_truth_table_equivalent(&raw, &opt, 8));",
    },
];

/// Look up explanations for a single resolved domain ID, or all 8 domains when `None`.
#[must_use]
pub fn select_explanations(domain_id: Option<&str>) -> Vec<&'static DomainExplanation> {
    match domain_id {
        Some(target) => EXPLANATIONS.iter().filter(|e| e.id == target).collect(),
        None => EXPLANATIONS.iter().collect(),
    }
}

/// Render `vericore explain` output in Markdown or JSON format.
#[must_use]
pub fn render_explain(domain_id: Option<&str>, format: ExplainFormat) -> String {
    let items = select_explanations(domain_id);
    match format {
        ExplainFormat::Markdown => {
            let mut out = String::new();
            if domain_id.is_none() {
                let _ = writeln!(
                    out,
                    "# VeriCore Plain-English Domain Guide (8 Proof-Carrying Domains)\n"
                );
            }
            for (idx, item) in items.iter().enumerate() {
                if idx > 0 {
                    out.push('\n');
                }
                let _ = writeln!(
                    out,
                    "## {} (`{}`): {}\n",
                    item.id, item.rust_module, item.title
                );
                let _ = writeln!(out, "### 1. The Real-World Bug\n");
                let _ = writeln!(out, "{}\n", item.real_world_bug);
                let _ = writeln!(out, "### 2. What Lean 4.36.0 Proves\n");
                let _ = writeln!(out, "{}", item.what_lean_proves);
                let files = item
                    .lean_files
                    .iter()
                    .map(|f| format!("`{f}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let theorems = item
                    .key_theorems
                    .iter()
                    .map(|t| format!("`{t}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(out, "- Lean proof files: {files}");
                let _ = writeln!(out, "- Key theorems: {theorems}\n");
                let _ = writeln!(out, "### 3. Safe Rust Usage\n");
                let _ = writeln!(out, "```rust\n{}\n```", item.safe_rust_usage);
            }
            out
        }
        ExplainFormat::Json => {
            let mut out = String::from("[\n");
            for (idx, item) in items.iter().enumerate() {
                let files_json = item
                    .lean_files
                    .iter()
                    .map(|f| format!("\"{}\"", json_escape(f)))
                    .collect::<Vec<_>>()
                    .join(", ");
                let thm_json = item
                    .key_theorems
                    .iter()
                    .map(|t| format!("\"{}\"", json_escape(t)))
                    .collect::<Vec<_>>()
                    .join(", ");
                let comma = if idx + 1 < items.len() { "," } else { "" };
                let _ = writeln!(
                    out,
                    "  {{\n    \"domain\": \"{}\",\n    \"ruleId\": \"{}\",\n    \"title\": \"{}\",\n    \"rustModule\": \"{}\",\n    \"rustCrate\": \"{}\",\n    \"leanFiles\": [{}],\n    \"keyTheorems\": [{}],\n    \"realWorldBug\": \"{}\",\n    \"whatLeanProves\": \"{}\",\n    \"safeRustUsage\": \"{}\"\n  }}{comma}",
                    json_escape(item.id),
                    json_escape(item.rule_id),
                    json_escape(item.title),
                    json_escape(item.rust_module),
                    json_escape(item.rust_crate),
                    files_json,
                    thm_json,
                    json_escape(item.real_world_bug),
                    json_escape(item.what_lean_proves),
                    json_escape(item.safe_rust_usage),
                );
            }
            out.push_str("]\n");
            out
        }
    }
}
