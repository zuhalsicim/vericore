// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

export const GITHUB_BLOB_BASE = "https://github.com/zuhalsicim/vericore/blob/main/";
export const THEOREM_PAGE_SIZE = 50;

export const DOMAIN_SPECS = [
  {
    id: "crypto",
    label: "Constant-time comparison",
    bug: "A byte-by-byte loop returns on the first mismatch or length difference, so response timing leaks how many leading bytes of a secret token matched. In ML-KEM (q = 3329), naive 16-bit signed Barrett multiplication also overflows i16 once |x| exceeds 31,625.",
    proof: "Bit-vector theorems prove that branchless masks and bitwise-OR slice folds inspect every byte without secret-dependent branches, and that wrapping two's-complement Barrett reduction maps all 65,536 i16 inputs into [-1664, 1664] congruent modulo 3329.",
    leanRefs: [
      { label: "Secrets.lean#L531", path: "lean/LibcruxVerify/Secrets.lean#L531" },
      { label: "Secrets.lean#L72", path: "lean/LibcruxVerify/Secrets.lean#L72" },
      { label: "MlKemArithmetic.lean#L214", path: "lean/LibcruxVerify/MlKemArithmetic.lean#L214" }
    ],
    fields: [
      { key: "secret", label: "Stored secret token", type: "text" },
      { key: "candidate", label: "Candidate input", type: "text" }
    ],
    failingPreset: {
      secret: "mk_live_9f8a7b6c",
      candidate: "mk_live_9f8a0000"
    },
    validPreset: {
      secret: "mk_live_9f8a7b6c",
      candidate: "mk_live_9f8a7b6c"
    },
    serialize(vals) {
      return `crypto\n${vals.secret}\n${vals.candidate}`;
    }
  },
  {
    id: "gpu_alloc",
    label: "GPU page aliasing",
    bug: "Aligning sub-allocations only to their own byte alignment can place a linear buffer and an optimal-tiled texture on the same Vulkan bufferImageGranularity page (such as 4096 bytes), corrupting tiled pixel data on the GPU.",
    proof: "The allocator proofs verify overflow-free power-of-two alignment, strict page separation between neighboring linear and tiled allocations, byte conservation across splits, and full coalescing back into one free block when drained.",
    leanRefs: [
      { label: "Granularity.lean#L100", path: "lean/GpuSuballocVerify/Granularity.lean#L100" },
      { label: "Alignment.lean#L97", path: "lean/GpuSuballocVerify/Alignment.lean#L97" },
      { label: "FreeList.lean#L923", path: "lean/GpuSuballocVerify/FreeList.lean#L923" }
    ],
    fields: [
      {
        key: "granularity",
        label: "Vulkan bufferImageGranularity",
        type: "select",
        options: [
          { value: "1024", label: "1024 B (1 KiB)" },
          { value: "4096", label: "4096 B (4 KiB)" },
          { value: "65536", label: "65536 B (64 KiB)" }
        ]
      },
      {
        key: "guard",
        label: "Granularity page check",
        type: "select",
        options: [
          { value: "1", label: "Enforce page separation" },
          { value: "0", label: "Disable page check (reproduce aliasing)" }
        ]
      },
      {
        key: "specs",
        label: "Allocation requests (kind:bytes,...)",
        type: "text",
        wide: true
      }
    ],
    failingPreset: {
      granularity: "4096",
      guard: "1",
      specs: "linear:2048,optimal:2048,linear:4096,optimal:8192"
    },
    validPreset: {
      granularity: "4096",
      guard: "1",
      specs: "linear:4096,optimal:4096,linear:4096,optimal:8192"
    },
    serialize(vals) {
      return `gpu_alloc\n${vals.granularity}\n${vals.guard}\n${vals.specs}`;
    }
  },
  {
    id: "virtio",
    label: "Virtqueue ring walk",
    bug: "A guest VM shares split-virtqueue descriptor memory directly with the host. Without a hop bound and subtraction-form range checks, a cyclic next pointer (0 -> 1 -> 2 -> 0) spins the host I/O thread forever and addr + len near u64::MAX wraps past zero.",
    proof: "Fuel-bounded walking visits at most queue_size descriptors and halts on any self-loop, lasso cycle, or out-of-bounds index, while 16-bit ring indices and DMA region bounds are checked without integer overflow.",
    leanRefs: [
      { label: "DescriptorChain.lean#L356", path: "lean/L4VirtioVerify/DescriptorChain.lean#L356" },
      { label: "DmaIsolation.lean#L136", path: "lean/L4VirtioVerify/DmaIsolation.lean#L136" },
      { label: "RingMath.lean#L179", path: "lean/L4VirtioVerify/RingMath.lean#L179" }
    ],
    fields: [
      {
        key: "queue_size",
        label: "Split virtqueue size",
        type: "select",
        options: [
          { value: "4", label: "4 slots" },
          { value: "8", label: "8 slots" },
          { value: "16", label: "16 slots" }
        ]
      },
      { key: "head_idx", label: "Head descriptor index", type: "text" },
      {
        key: "chain",
        label: "Descriptor table (len:flags:next,...)",
        type: "text",
        wide: true
      }
    ],
    failingPreset: {
      queue_size: "8",
      head_idx: "0",
      chain: "64:NEXT:1,64:NEXT:2,64:NEXT:0,64:NONE:0"
    },
    validPreset: {
      queue_size: "8",
      head_idx: "0",
      chain: "64:NEXT:1,128:NEXT:2,256:WRITE:0"
    },
    serialize(vals) {
      return `virtio\n${vals.queue_size}\n${vals.head_idx}\n${vals.chain}`;
    }
  },
  {
    id: "prob",
    label: "Probability bounds",
    bug: "Multiplying marginal failure rates P(A) * P(B) assumes independence and understates correlated outages, while floating-point checks can accept cross-service probability estimates that cannot coexist in any joint distribution.",
    proof: "Over finite sample spaces with exact rationals, Frechet-Boole conjunction, disjunction, and conditional intervals contain every valid joint probability without assuming independence, and an inverted interval (lo > hi) proves no joint distribution exists.",
    leanRefs: [
      { label: "Bounds.lean#L60", path: "lean/ProbConsistencyGuard/Bounds.lean#L60" },
      { label: "Bounds.lean#L194", path: "lean/ProbConsistencyGuard/Bounds.lean#L194" },
      { label: "Propagation.lean#L281", path: "lean/ProbConsistencyGuard/Propagation.lean#L281" }
    ],
    fields: [
      { key: "pa", label: "Marginal P(A)", type: "text" },
      { key: "pb", label: "Marginal P(B)", type: "text" },
      { key: "pab", label: "Candidate joint P(A and B)", type: "text" }
    ],
    failingPreset: {
      pa: "17/20",
      pb: "17/20",
      pab: "3/5"
    },
    validPreset: {
      pa: "17/20",
      pb: "17/20",
      pab: "4/5"
    },
    serialize(vals) {
      return `prob\n${vals.pa}\n${vals.pb}\n${vals.pab}`;
    }
  },
  {
    id: "storage",
    label: "Crash writeback & sagas",
    bug: "Validating a storage batch up front without re-checking versions at commit time lets a second write clobber an earlier commit in the same batch, clearing all batch dirty bits loses rejected writes, and scrambled saga crash logs can break rollback ordering.",
    proof: "Commit-time version re-checks and selective dirty-bit clearing preserve rejected and hard-pinned pages in ClawVM, and rank-sorted Steno event logs replay monotonically through saga unwinding and parent-child crash recovery.",
    leanRefs: [
      { label: "Writeback.lean#L199", path: "lean/ClawVMVerify/Writeback.lean#L199" },
      { label: "Writeback.lean#L301", path: "lean/ClawVMVerify/Writeback.lean#L301" },
      { label: "StenoAudit.lean#L240", path: "lean/StenoAudit.lean#L240" }
    ],
    fields: [
      {
        key: "scenario",
        label: "Writeback & saga recovery scenario",
        type: "select",
        wide: true,
        options: [
          {
            value: "stale_epoch_write",
            label: "Concurrent v=1 batch writeback clobber and rejected dirty-bit check"
          },
          {
            value: "crash_before_commit",
            label: "Crash after Phase-2 validation with hard-pinned page protection"
          },
          {
            value: "mid_saga_node_failure",
            label: "Out-of-order Steno UndoFailed crash log and DAG parent check"
          },
          {
            value: "clean_commit",
            label: "Clean 3-phase commit and completed saga baseline"
          }
        ]
      }
    ],
    failingPreset: {
      scenario: "stale_epoch_write"
    },
    validPreset: {
      scenario: "clean_commit"
    },
    serialize(vals) {
      return `storage\n${vals.scenario}`;
    }
  },
  {
    id: "sql",
    label: "SQL NULL rewrites",
    bug: "Rewriting WHERE x NOT IN (SELECT y FROM t) into NOT EXISTS returns identical rows on non-null test data, then quietly changes query results when t contains NULL because NOT IN evaluates to Kleene UNKNOWN and drops the row while NOT EXISTS keeps it.",
    proof: "In Kleene strong three-valued logic, Lean proves the NULL counterexample for unguarded rewrites, proves exact equivalence when the column schema enforces NOT NULL, and verifies that outer AND Row-Level Security filters cannot be bypassed by OR predicates.",
    leanRefs: [
      { label: "SqlRewriteGuard.lean#L132", path: "lean/SqlRewriteGuard.lean#L132" },
      { label: "SqlRewriteGuard.lean#L164", path: "lean/SqlRewriteGuard.lean#L164" },
      { label: "SqlRewriteGuard.lean#L195", path: "lean/SqlRewriteGuard.lean#L195" }
    ],
    fields: [
      {
        key: "rule",
        label: "Candidate SQL rewrite rule",
        type: "select",
        wide: true,
        options: [
          {
            value: "not_in_nullable",
            label: "WHERE x NOT IN (SELECT y FROM t) -> NOT EXISTS (breaks on NULL)"
          },
          {
            value: "coalesce_predicate",
            label: "WHERE COALESCE(x, default) <> y -> WHERE x <> y (breaks on NULL)"
          },
          {
            value: "tautology_or_not_null_unsafe",
            label: "WHERE q AND (x = y OR NOT (x = y)) -> WHERE q (breaks on NULL)"
          },
          {
            value: "de_morgan_3vl",
            label: "WHERE NOT (p AND (q OR r)) -> (NOT p) OR ((NOT q) AND (NOT r)) (sound in 3VL)"
          },
          {
            value: "inner_filter_pushdown",
            label: "Outer AND tenant filter with inner conjunctive pushdown (sound in 3VL)"
          }
        ]
      }
    ],
    failingPreset: {
      rule: "not_in_nullable"
    },
    validPreset: {
      rule: "de_morgan_3vl"
    },
    serialize(vals) {
      return `sql\n${vals.rule}`;
    }
  },
  {
    id: "automata",
    label: "Reversible automata",
    bug: "A discrete physical simulation with a boundary wrap bug or irreversible state collision still produces a smooth macroscopic entropy curve, hiding lost microstates and broken time-reversal symmetry.",
    proof: "Radius-1 cellular automata obey a strict c <= 1 causal light cone, second-order reversible rules and 2D Margolus HPP block gases invert bit-for-bit with zero Landauer bit erasure, and any non-injective map forces state collisions.",
    leanRefs: [
      { label: "Causality.lean#L95", path: "lean/Finitum/Causality.lean#L95" },
      { label: "Conservation.lean#L71", path: "lean/Finitum/Conservation.lean#L71" },
      { label: "Landauer.lean#L138", path: "lean/Finitum/Landauer.lean#L138" }
    ],
    fields: [
      {
        key: "mode",
        label: "Dynamics rule",
        type: "select",
        options: [
          { value: "reversible", label: "Second-order reversible Rule 30 + 2D HPP gas" },
          { value: "rule30", label: "First-order irreversible Rule 30 collision audit" }
        ]
      },
      { key: "seed", label: "64-bit initial seed", type: "text" },
      { key: "steps", label: "Steps (0..64)", type: "text" }
    ],
    failingPreset: {
      mode: "rule30",
      seed: "0x0000000100000000",
      steps: "14"
    },
    validPreset: {
      mode: "reversible",
      seed: "0x517cc1b727220a95",
      steps: "16"
    },
    serialize(vals) {
      return `automata\n${vals.mode}\n${vals.seed}\n${vals.steps}`;
    }
  },
  {
    id: "circuit",
    label: "Quantum gate cancellation",
    bug: "Unrolling 3-qubit Toffoli (CCX) and Fredkin (CSWAP) gates into 15 or more 1-qubit and 2-qubit Clifford+T gates before running inverse cancellation hides adjacent and disjoint-wire commuting 3-qubit pairs (the ordering bug fixed in Qiskit/qiskit#17753).",
    proof: "Well-formed X, CX, SWAP, CCX, and CSWAP gates are involutions, gates on disjoint wire masks commute, and cancelling self-inverse pairs before 3-qubit unrolling preserves computational-basis truth tables while reducing gate count.",
    leanRefs: [
      { label: "CircuitVerify.lean#L179", path: "lean/CircuitVerify.lean#L179" },
      { label: "CircuitVerify.lean#L487", path: "lean/CircuitVerify.lean#L487" },
      { label: "CircuitVerify.lean#L661", path: "lean/CircuitVerify.lean#L661" }
    ],
    fields: [
      {
        key: "gates",
        label: "Gate sequence (comma or space separated, wires 0..7)",
        type: "text",
        wide: true
      }
    ],
    failingPreset: {
      gates: "H:0,CCX:0:1:2,CCX:0:1:2,CSWAP:0:1:2,CSWAP:0:1:2,CX:0:1"
    },
    validPreset: {
      gates: "H:0,CCX:0:1:2,X:5,CCX:1:0:2,CSWAP:3:4:7,CX:5:6,CSWAP:3:7:4,CX:5:6"
    },
    serialize(vals) {
      return `circuit\n${vals.gates}`;
    }
  },
  {
    id: "ifc",
    label: "Delegated MCP & archives",
    bug: "Checking tool permissions per call without merging returning child taint lets a short-lived subagent read a vault secret, return to an untainted parent, and exfiltrate to a public issue, while entry-only tar/zip checks miss relative symlinks (sub/link -> ../../etc/passwd) that escape the extraction root.",
    proof: "DelegatedMcpIfc proves monotone capability intersection on child spawn, confidentiality join propagation across reads and child returns, zero secret-to-public exfiltration even under human approval, outsider high-impact gating, and sticky emergency stop.",
    leanRefs: [
      { label: "Safety.lean#L365", path: "lean/DelegatedMcpIfc/Safety.lean#L365" },
      { label: "Monitor.lean#L121", path: "lean/DelegatedMcpIfc/Monitor.lean#L121" },
      { label: "Mutants.lean#L1", path: "lean/DelegatedMcpIfc/Mutants.lean#L1" }
    ],
    fields: [
      {
        key: "scenario",
        label: "Multi-agent MCP trace scenario",
        type: "select",
        wide: true,
        options: [
          {
            value: "delegated_secret_exfil",
            label: "Child reads vault secret, returns to parent, parent opens public issue with Approve"
          },
          {
            value: "outsider_untrusted_steering",
            label: "Session fetches untrusted web page then writes internal CI config without approval"
          },
          {
            value: "capability_escalation",
            label: "Read-only delegated child attempts internal repository write"
          },
          {
            value: "clean_internal_flow",
            label: "Attenuated child writes authorized internal audit report"
          }
        ]
      },
      { key: "entry_path", label: "Archive entry path", type: "text" },
      { key: "symlink_target", label: "Archive symlink target (or none)", type: "text" }
    ],
    failingPreset: {
      scenario: "delegated_secret_exfil",
      entry_path: "sub/link",
      symlink_target: "../../etc/passwd"
    },
    validPreset: {
      scenario: "clean_internal_flow",
      entry_path: "lib/current/libvericore.so",
      symlink_target: "../v1/libvericore.so"
    },
    serialize(vals) {
      return `ifc\n${vals.scenario}\n${vals.entry_path}\n${vals.symlink_target}`;
    }
  },
  {
    id: "cps",
    label: "Rational LDLT & peg jamming",
    bug: "Floating-point SDP solvers accept candidate Lyapunov Gram matrices whose tiny negative eigenvalues (such as -5e-7) fall inside 1e-5 solver tolerances, and clamping robotic peg-insertion forces independently per axis violates Whitney's coupled two-point friction-moment inequality.",
    proof: "LyapunovLean4 verifies global positive definiteness and strict Lie descent via exact rational division-only LDLT Sum-of-Squares decompositions while refuting false float candidates, and CadPegSafety proves idempotent 5-invariant no-jamming wrench projection.",
    leanRefs: [
      { label: "SOS.lean#L175", path: "lean/LyapunovLean4/SOS.lean#L175" },
      { label: "WhitneyJamming.lean#L76", path: "lean/CadPegSafety/WhitneyJamming.lean#L76" },
      { label: "Shield.lean#L113", path: "lean/CadPegSafety/Shield.lean#L113" }
    ],
    fields: [
      {
        key: "gram",
        label: "Symmetric rational Gram matrix (rows separated by ';')",
        type: "text",
        wide: true
      },
      {
        key: "wrench",
        label: "Whitney peg parameters (mu, f1, f2, M/R, Fz)",
        type: "text",
        wide: true
      }
    ],
    failingPreset: {
      gram: "1, 1; 1, 999999/1000000",
      wrench: "1/5, 30, 5, 8, 12"
    },
    validPreset: {
      gram: "4, 2, -2; 2, 5, 1; -2, 1, 6",
      wrench: "1/5, 10, 5, 2, 8"
    },
    serialize(vals) {
      return `cps\n${vals.gram}\n${vals.wrench}`;
    }
  },
  {
    id: "pipeline",
    label: "5-stage pipeline",
    bug: "End-to-end autonomous pipelines cross multiple trust boundaries at once: archive ingestion, multi-agent MCP tool calls, multi-tenant SQL telemetry, cyber-physical controller synthesis, and MMIO actuator writes.",
    proof: "Chains DelegatedMcpIfc capability/taint guards, SqlRewriteGuard Kleene 3VL RLS conjunction, LyapunovLean4 & CadPegSafety exact rational LDLT + Whitney margin, L4VirtioVerify subtraction-form MMIO bounds, and Finitum SHA-256 Merkle sealing.",
    leanRefs: [
      { label: "Safety.lean#L365", path: "lean/DelegatedMcpIfc/Safety.lean#L365" },
      { label: "SqlRewriteGuard.lean#L195", path: "lean/SqlRewriteGuard.lean#L195" },
      { label: "SOS.lean#L175", path: "lean/LyapunovLean4/SOS.lean#L175" },
      { label: "DmaIsolation.lean#L136", path: "lean/L4VirtioVerify/DmaIsolation.lean#L136" }
    ],
    fields: [],
    failingPreset: {},
    validPreset: {},
    serialize() {
      return "pipeline";
    }
  }
];

export const LIBRARY_FILTERS = [
  { id: "All", label: "All 13 libraries" },
  { id: "LibcruxVerify", label: "LibcruxVerify" },
  { id: "GpuSuballocVerify", label: "GpuSuballocVerify" },
  { id: "L4VirtioVerify", label: "L4VirtioVerify" },
  { id: "ProbConsistencyGuard", label: "ProbConsistencyGuard" },
  { id: "ClawVMVerify", label: "ClawVMVerify" },
  { id: "StenoAudit", label: "StenoAudit" },
  { id: "SqlRewriteGuard", label: "SqlRewriteGuard" },
  { id: "Finitum", label: "Finitum" },
  { id: "CircuitVerify", label: "CircuitVerify" },
  { id: "DelegatedMcpIfc", label: "DelegatedMcpIfc" },
  { id: "CompositionalGridSynth", label: "CompositionalGridSynth" },
  { id: "LyapunovLean4", label: "LyapunovLean4" },
  { id: "CadPegSafety", label: "CadPegSafety" }
];

export const SUITE_LABELS = {
  crypto: "Constant-time comparison",
  "gpu-alloc": "GPU page aliasing",
  virtio: "Virtqueue & MMIO bounds",
  prob: "Probability bounds",
  storage: "Crash writeback & sagas",
  sql: "SQL NULL rewrites",
  automata: "Reversible automata & grid synth",
  circuit: "Quantum gate cancellation",
  ifc: "Delegated MCP & archive paths",
  cps: "Rational LDLT & peg jamming"
};

export const STACK_SNIPPETS = {
  rust: [
    'vericore = { git = "https://github.com/zuhalsicim/vericore", tag = "v1.2.0" }',
    "",
    "use vericore::virtio::CheckedMmioRegion; // 32 Lean 4.36.0 theorems, zero u64::MAX wraparound",
    "assert!(!CheckedMmioRegion::new(0x1000, 256, false).unwrap().contains_access(u64::MAX - 3, 8, false));"
  ].join("\n"),
  cpp: [
    '#include "vericore.h"  // Zero-unsafe C11 / C++20 byte-buffer & scalar FFI',
    "",
    "assert(vericore_ffi_mmio_contains_access(0x1000, 256, 0, UINT64_MAX - 3, 8, 0) == 0);",
    'std::string json = vericore::invoke("cps\\n1, 1; 1, 999999/1000000\\n1/5, 30, 5, 8, 12");'
  ].join("\n"),
  lean: [
    "# Drop into GitHub Actions / Lake CI:",
    "vericore certify --lean-dir . --format sarif --output vericore-audit.sarif",
    "# Rejects sorry, Classical.choice, ofReduceBool, trustCompiler, @[extern], @[implemented_by], @[csimp], axiom"
  ].join("\n"),
  physdeck: [
    "# Closed loop: Python runtime check -> VeriCore exact rational LDLT -> PhysDeck visual wedge trace",
    "from invaria.adapters.cps import certify_polynomial_lyapunov",
    "cert = certify_polynomial_lyapunov(v_gram, neg_vdot_gram)",
    'cert.emit_lean4("Plant.lean") if cert.verified else cert.to_physdeck_trace("wedge.json")'
  ].join("\n")
};

export function resolveDomainFromHash() {
  const raw = (window.location.hash || "").replace(/^#/, "");
  if (!raw) {
    return null;
  }
  const params = new URLSearchParams(raw);
  const candidate = (params.get("domain") || raw).trim().replace(/-/g, "_");
  const found = DOMAIN_SPECS.find((s) => s.id === candidate);
  return found || null;
}
