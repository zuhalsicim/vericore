(() => {
  "use strict";

  const GITHUB_BLOB_BASE = "https://github.com/zuhalsicim/vericore/blob/main/";
  const THEOREM_PAGE_SIZE = 50;
  const PHYSDECK_BASE_URL = "https://zuhalsicimkaradavut.com/physdeck/";
  const INVARIA_BASE_URL = "https://zuhalsicimkaradavut.com/invaria/";

  const DOMAIN_TO_INVARIA_GATE = {
    crypto: "safety.python_sandbox_diff",
    gpu_alloc: "precision.krylov_defect",
    virtio: "safety.python_sandbox_diff",
    prob: "stats.Frechet_prob_bounds",
    storage: "safety.tenant_log_isolation",
    sql: "safety.tenant_log_isolation",
    automata: "precision.reduction_determinism",
    circuit: "quantum.cptp_trace_positivity",
    ifc: "safety.clinical_phi_scan",
    cps: "geometry.oriented_aabb_clearance",
    pipeline: "stats.Frechet_prob_bounds"
  };

  function encodeBase64UrlUtf8(rawText) {
    const bytes = new TextEncoder().encode(rawText);
    let binary = "";
    for (let i = 0; i < bytes.length; i += 1) {
      binary += String.fromCharCode(bytes[i]);
    }
    return btoa(binary).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/g, "");
  }

  function buildPhysDeckPermalinkFromWasm(data) {
    if (!data || !data.command) {
      return `${PHYSDECK_BASE_URL}#deck=trace-inspector`;
    }
    const cmd = String(data.command);
    let frames = [];
    let verdict = "PASS";
    let summary = data.verified?.summary || `VeriCore ${cmd} check`;

    if (cmd === "gpu_alloc" && Array.isArray(data.verified?.allocations)) {
      const hasNaiveConflict = Boolean(data.naive?.pageConflicts > 0);
      verdict = hasNaiveConflict ? "FAIL" : "PASS";
      frames = data.verified.allocations.map((va, idx) => {
        const na = (data.naive && data.naive.allocations && data.naive.allocations[idx]) || va;
        return {
          step: idx,
          label: `${va.kind}_${idx}`,
          values: [Number(na.offset || 0), Number(na.startPage || 0)],
          reference: [Number(va.offset || 0), Number(va.startPage || 0)],
          defect: na.pageConflict ? 1 : 0
        };
      });
    } else if (cmd === "cps") {
      const ok = Boolean(data.verified?.psdCertified && data.verified?.whitneyNoJamming);
      verdict = ok ? "PASS" : "FAIL";
      const approxDet = Number(data.naive?.approxDet2x2 || 0);
      frames = [
        {
          step: 0,
          label: "approx_det_2x2",
          values: [approxDet],
          reference: [0],
          defect: data.verified?.psdCertified ? 0 : 1
        },
        {
          step: 1,
          label: "whitney_jam_guard",
          values: [data.verified?.whitneyNoJamming ? 1 : 0],
          reference: [1],
          defect: data.verified?.whitneyNoJamming ? 0 : 1
        }
      ];
    } else if (cmd === "virtio") {
      verdict = data.verified?.accepted ? "PASS" : "FAIL";
      frames = [
        {
          step: 0,
          label: "descriptor_hops",
          values: [Number(data.naive?.hopsExecuted || 0)],
          reference: [Number(data.verified?.validatedHops || 0)],
          defect: data.naive?.infiniteLoop || data.naive?.oobSlot !== null ? 1 : 0
        }
      ];
    } else if (cmd === "prob") {
      verdict = data.coherent ? "PASS" : "FAIL";
      frames = [
        {
          step: 0,
          label: "assumed_independent_pab",
          values: [Number(data.naive?.assumedIndependentProduct || 0)],
          reference: [Number(data.coherent ? 1 : 0)],
          defect: data.coherent ? 0 : 1
        }
      ];
    } else if (cmd === "automata") {
      verdict = Number(data.naive?.collisions || 0) > 0 ? "HOLD" : "PASS";
      frames = [
        {
          step: 0,
          label: "state_collisions",
          values: [Number(data.naive?.collisions || 0)],
          reference: [Number(data.lightConeViolations || 0)],
          defect: Number(data.bitsErasedPerStep || 0)
        }
      ];
    } else if (cmd === "circuit") {
      verdict = "PASS";
      frames = [
        {
          step: 0,
          label: "unrolled_1q2q_gates",
          values: [Number(data.naiveUnrolled1q2qGates || 0)],
          reference: [Number(data.verifiedUnrolled1q2qGates || 0)],
          defect: Number(data.unrolledGatesSaved || 0)
        }
      ];
    } else if (cmd === "pipeline" && Array.isArray(data.stages)) {
      verdict = "PASS";
      frames = data.stages.map((st, idx) => ({
        step: idx,
        label: String(st.stage || `stage_${idx}`),
        values: [st.naiveBypassed ? 1 : 0],
        reference: [st.verifiedPassed ? 1 : 0],
        defect: st.naiveBypassed ? 1 : 0
      }));
    } else {
      const flagged =
        cmd === "sql"
          ? !data.sound
          : cmd === "ifc"
            ? !data.verified?.mcpExecuted || !data.verified?.archiveAccepted
            : cmd === "storage"
              ? Boolean(data.naive?.corrupted)
              : !data.verified?.tokensEqual;
      verdict = flagged ? "FAIL" : "PASS";
      frames = [
        {
          step: 0,
          label: `vericore.${cmd}`,
          values: [flagged ? 1 : 0],
          reference: [0],
          defect: flagged ? 1 : 0
        }
      ];
    }

    if (frames.length === 0) {
      frames = [{ step: 0, label: cmd, values: [0], reference: [0], defect: 0 }];
    }
    const trace = {
      schema: "physdeck.trace.v1",
      source: "vericore",
      version: "1.1.1",
      title: `VeriCore (${cmd}): ${verdict}`,
      gateName: `vericore.${cmd}`,
      verdict,
      summary: String(summary),
      frames
    };
    return `${PHYSDECK_BASE_URL}#trace=${encodeBase64UrlUtf8(JSON.stringify(trace))}`;
  }

  function syncCrossSuiteLinks(domainId, wasmData) {
    const physBtn = document.getElementById("btn-open-physdeck");
    const invBtn = document.getElementById("btn-open-invaria");
    if (physBtn) {
      physBtn.href = buildPhysDeckPermalinkFromWasm(wasmData);
    }
    if (invBtn) {
      const gate = DOMAIN_TO_INVARIA_GATE[domainId] || "precision.float32_stagnation";
      invBtn.href = `${INVARIA_BASE_URL}#gate=${encodeURIComponent(gate)}`;
    }
  }

  function resolveDomainFromHash() {
    const raw = (window.location.hash || "").replace(/^#/, "");
    if (!raw) {
      return null;
    }
    const params = new URLSearchParams(raw);
    const candidate = (params.get("domain") || raw).trim().replace(/-/g, "_");
    const found = DOMAIN_SPECS.find((s) => s.id === candidate);
    return found || null;
  }

  const DOMAIN_SPECS = [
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

  const LIBRARY_FILTERS = [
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

  const SUITE_LABELS = {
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

  const encoder = new TextEncoder();
  const decoder = new TextDecoder("utf-8");

  let wasmApi = null;
  let activeDomainId = DOMAIN_SPECS[0].id;
  let allTheorems = [];
  let activeLibrary = "All";
  let visibleTheoremLimit = THEOREM_PAGE_SIZE;

  const els = {
    themeToggle: document.getElementById("theme-toggle"),
    domainTabs: document.getElementById("domain-tabs"),
    domainBugCopy: document.getElementById("domain-bug-copy"),
    domainProofCopy: document.getElementById("domain-proof-copy"),
    domainLeanLinks: document.getElementById("domain-lean-links"),
    labForm: document.getElementById("lab-form"),
    domainInputs: document.getElementById("domain-inputs"),
    btnPresetFailing: document.getElementById("btn-preset-failing"),
    btnPresetValid: document.getElementById("btn-preset-valid"),
    btnRunWasm: document.getElementById("btn-run-wasm"),
    wasmTiming: document.getElementById("wasm-timing"),
    labError: document.getElementById("lab-error"),
    naiveCard: document.getElementById("naive-card"),
    naiveTag: document.getElementById("naive-tag"),
    naiveSummary: document.getElementById("naive-summary"),
    naiveMetrics: document.getElementById("naive-metrics"),
    checkedCard: document.getElementById("checked-card"),
    checkedTag: document.getElementById("checked-tag"),
    checkedSummary: document.getElementById("checked-summary"),
    checkedMetrics: document.getElementById("checked-metrics"),
    traceWrap: document.getElementById("domain-trace-wrap"),
    traceTitle: document.getElementById("domain-trace-title"),
    traceBody: document.getElementById("domain-trace-body"),
    rawWasmJson: document.getElementById("raw-wasm-json"),
    btnRunSuite: document.getElementById("btn-run-suite"),
    suiteStatus: document.getElementById("suite-status"),
    suiteTableWrap: document.getElementById("suite-table-wrap"),
    suiteTbody: document.getElementById("suite-tbody"),
    suiteTfootRow: document.getElementById("suite-tfoot-row"),
    theoremSearch: document.getElementById("theorem-search"),
    selectVisibility: document.getElementById("select-visibility"),
    theoremCount: document.getElementById("theorem-count"),
    libraryFilters: document.getElementById("library-filters"),
    theoremTbody: document.getElementById("theorem-tbody"),
    btnMoreTheorems: document.getElementById("btn-more-theorems")
  };

  /* Theme toggle stored in localStorage.getItem("theme") */
  function effectiveTheme() {
    const explicit = document.documentElement.dataset.theme;
    if (explicit === "light" || explicit === "dark") {
      return explicit;
    }
    return window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches
      ? "dark"
      : "light";
  }

  function syncThemeButton() {
    const isDark = effectiveTheme() === "dark";
    els.themeToggle.textContent = isDark ? "Light theme" : "Dark theme";
    els.themeToggle.setAttribute("aria-pressed", String(isDark));
  }

  function initTheme() {
    syncThemeButton();
    els.themeToggle.addEventListener("click", () => {
      const next = effectiveTheme() === "dark" ? "light" : "dark";
      document.documentElement.dataset.theme = next;
      try {
        localStorage.setItem("theme", next);
      } catch {
        // Storage may be unavailable in restricted contexts.
      }
      syncThemeButton();
    });
    if (window.matchMedia) {
      const mq = window.matchMedia("(prefers-color-scheme: dark)");
      if (typeof mq.addEventListener === "function") {
        mq.addEventListener("change", () => {
          if (!document.documentElement.dataset.theme) {
            syncThemeButton();
          }
        });
      }
    }
  }

  /* WebAssembly kernel initialization & byte-buffer FFI */
  function resolveExport(exportsObj, targetName) {
    if (typeof exportsObj[targetName] === "function") {
      return exportsObj[targetName];
    }
    const suffix = `${targetName.length}${targetName}`;
    const key = Object.keys(exportsObj).find(
      (k) => k.endsWith(suffix) && typeof exportsObj[k] === "function"
    );
    return key ? exportsObj[key] : null;
  }

  function invokeWasmProtocol(payload) {
    if (!wasmApi) {
      throw new Error("WebAssembly kernel is not loaded yet.");
    }
    const inputBytes = encoder.encode(payload);
    const t0 = performance.now();
    wasmApi.resetInput();
    for (let i = 0; i < inputBytes.length; i += 1) {
      wasmApi.pushInputByte(inputBytes[i]);
    }
    const outLen = wasmApi.invoke() >>> 0;
    const outBytes = new Uint8Array(outLen);
    for (let i = 0; i < outLen; i += 1) {
      outBytes[i] = wasmApi.readOutputByte(i);
    }
    const elapsedMs = performance.now() - t0;
    const jsonText = decoder.decode(outBytes);
    const parsed = JSON.parse(jsonText);
    return { parsed, jsonText, elapsedMs };
  }

  async function initWasm() {
    try {
      const response = await fetch("./vericore_wasm.wasm");
      if (!response.ok) {
        throw new Error(`HTTP ${response.status} fetching vericore_wasm.wasm`);
      }
      const buffer = await response.arrayBuffer();
      const sizeKb = (buffer.byteLength / 1024).toFixed(1);
      const instantiated = await WebAssembly.instantiate(buffer, {});
      const exp = instantiated.instance.exports;

      const resetInput = resolveExport(exp, "vericore_wasm_reset_input");
      const pushInputByte = resolveExport(exp, "vericore_wasm_push_input_byte");
      const invoke = resolveExport(exp, "vericore_wasm_invoke");
      const readOutputByte = resolveExport(exp, "vericore_wasm_read_output_byte");

      if (!resetInput || !pushInputByte || !invoke || !readOutputByte) {
        throw new Error("Missing required vericore_wasm FFI exports.");
      }

      wasmApi = { resetInput, pushInputByte, invoke, readOutputByte, sizeKb };
      els.btnRunWasm.disabled = false;
      els.btnRunSuite.disabled = false;
      els.suiteStatus.textContent = `WebAssembly module ready (${sizeKb} KB, 0 unsafe blocks)`;

      runCurrentDomainInWasm();
    } catch (err) {
      els.wasmTiming.textContent = "WebAssembly load failed";
      els.suiteStatus.textContent = "WebAssembly load failed";
      showLabError(`Could not load vericore_wasm.wasm: ${err.message}`);
    }
  }

  function currentDomainSpec() {
    return DOMAIN_SPECS.find((d) => d.id === activeDomainId) || DOMAIN_SPECS[0];
  }

  function renderDomainTabs() {
    els.domainTabs.textContent = "";
    DOMAIN_SPECS.forEach((spec) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.role = "tab";
      btn.ariaSelected = String(spec.id === activeDomainId);
      btn.className = spec.id === activeDomainId ? "tab-btn active" : "tab-btn";
      btn.textContent = spec.label;
      btn.addEventListener("click", () => {
        activeDomainId = spec.id;
        try {
          window.history.replaceState(null, "", `#domain=${spec.id}`);
        } catch {
          // Ignore hash update errors in sandboxed iframes.
        }
        renderDomainTabs();
        mountDomainSpec(spec, spec.failingPreset);
        syncCrossSuiteLinks(spec.id, null);
        if (wasmApi) {
          runCurrentDomainInWasm();
        }
      });
      els.domainTabs.appendChild(btn);
    });
  }

  function mountDomainSpec(spec, presetValues) {
    els.domainBugCopy.textContent = spec.bug;
    els.domainProofCopy.textContent = spec.proof;
    els.domainLeanLinks.textContent = "";

    spec.leanRefs.forEach((ref) => {
      const link = document.createElement("a");
      link.className = "lean-link";
      link.href = `${GITHUB_BLOB_BASE}${ref.path}`;
      link.target = "_blank";
      link.rel = "noopener noreferrer";
      link.textContent = ref.label;
      els.domainLeanLinks.appendChild(link);
    });

    els.domainInputs.textContent = "";
    spec.fields.forEach((field) => {
      const wrap = document.createElement("div");
      wrap.className = field.wide ? "field field-wide" : "field";

      const id = `field-${spec.id}-${field.key}`;
      const lbl = document.createElement("label");
      lbl.className = "field-label";
      lbl.htmlFor = id;
      lbl.textContent = field.label;
      wrap.appendChild(lbl);

      if (field.type === "select") {
        const sel = document.createElement("select");
        sel.id = id;
        sel.name = field.key;
        sel.className = "field-select";
        field.options.forEach((opt) => {
          const o = document.createElement("option");
          o.value = opt.value;
          o.textContent = opt.label;
          sel.appendChild(o);
        });
        sel.value = presetValues[field.key] ?? field.options[0].value;
        sel.addEventListener("change", () => {
          if (wasmApi) {
            runCurrentDomainInWasm();
          }
        });
        wrap.appendChild(sel);
      } else {
        const inp = document.createElement("input");
        inp.id = id;
        inp.name = field.key;
        inp.type = "text";
        inp.className = "field-input";
        inp.value = presetValues[field.key] ?? "";
        wrap.appendChild(inp);
      }

      els.domainInputs.appendChild(wrap);
    });
  }

  function readFormValues(spec) {
    const out = {};
    spec.fields.forEach((field) => {
      const el = document.getElementById(`field-${spec.id}-${field.key}`);
      out[field.key] = el ? el.value : "";
    });
    return out;
  }

  function applyPreset(values) {
    const spec = currentDomainSpec();
    spec.fields.forEach((field) => {
      const el = document.getElementById(`field-${spec.id}-${field.key}`);
      if (el && Object.prototype.hasOwnProperty.call(values, field.key)) {
        el.value = values[field.key];
      }
    });
    if (wasmApi) {
      runCurrentDomainInWasm();
    }
  }

  function showLabError(msg) {
    if (!msg) {
      els.labError.classList.add("hidden");
      els.labError.textContent = "";
      return;
    }
    els.labError.textContent = msg;
    els.labError.classList.remove("hidden");
  }

  function setTag(tagEl, cardEl, text, tone) {
    tagEl.textContent = text;
    tagEl.className = `tag tag-${tone}`;
    cardEl.classList.remove("tone-red", "tone-teal");
    if (tone === "red") {
      cardEl.classList.add("tone-red");
    } else if (tone === "teal") {
      cardEl.classList.add("tone-teal");
    }
  }

  function renderKvGrid(container, pairs) {
    container.textContent = "";
    pairs.forEach(([k, v]) => {
      const cell = document.createElement("div");
      cell.className = "kv-cell";
      const dt = document.createElement("dt");
      dt.textContent = k;
      const dd = document.createElement("dd");
      dd.textContent = String(v);
      cell.appendChild(dt);
      cell.appendChild(dd);
      container.appendChild(cell);
    });
  }

  function renderTraceSection(data) {
    els.traceBody.textContent = "";
    els.traceWrap.classList.add("hidden");

    if (data.command === "gpu_alloc" && Array.isArray(data.verified?.allocations)) {
      els.traceTitle.textContent = `Page placement trace (bufferImageGranularity = ${data.granularity} B)`;
      const tableWrap = document.createElement("div");
      tableWrap.className = "table-wrap";
      const tbl = document.createElement("table");
      tbl.className = "data-table";
      tbl.innerHTML =
        "<thead><tr><th scope=\"col\">#</th><th scope=\"col\">Kind</th><th scope=\"col\">Unchecked offset (pages)</th><th scope=\"col\">Unchecked page</th><th scope=\"col\">Checked offset (pages)</th><th scope=\"col\">Checked page</th></tr></thead>";
      const tb = document.createElement("tbody");
      data.verified.allocations.forEach((va, i) => {
        const na = data.naive.allocations[i] || {};
        const tr = document.createElement("tr");
        const cells = [
          `#${i}`,
          va.kind,
          `${na.offset} B (p${na.startPage}..p${na.endPage})`,
          na.pageConflict ? "shared page conflict" : "separate",
          `${va.offset} B (p${va.startPage}..p${va.endPage})`,
          va.pageConflict ? "shared page conflict" : "isolated"
        ];
        cells.forEach((c, idx) => {
          const td = document.createElement("td");
          if (idx === 3 && na.pageConflict) {
            td.className = "status-bad";
          } else if (idx === 5 && !va.pageConflict) {
            td.className = "status-ok";
          }
          td.textContent = c;
          tr.appendChild(td);
        });
        tb.appendChild(tr);
      });
      tbl.appendChild(tb);
      tableWrap.appendChild(tbl);
      els.traceBody.appendChild(tableWrap);
      els.traceWrap.classList.remove("hidden");
    } else if (data.command === "storage" && Array.isArray(data.phases)) {
      els.traceTitle.textContent = `Writeback & saga transition trace (${data.scenario})`;
      const ol = document.createElement("ol");
      ol.className = "phase-list";
      data.phases.forEach((stepText) => {
        const li = document.createElement("li");
        li.textContent = stepText;
        ol.appendChild(li);
      });
      els.traceBody.appendChild(ol);
      els.traceWrap.classList.remove("hidden");
    } else if (data.command === "sql") {
      els.traceTitle.textContent = `Kleene three-valued logic check (${data.assignmentsChecked} truth assignments)`;
      const pre = document.createElement("pre");
      const lines = [
        `Original  : ${data.originalSql}`,
        `Rewritten : ${data.rewrittenSql}`,
        `Result    : ${data.sound ? "Equivalent across all 3^k Kleene assignments" : "Not equivalent under nullable Kleene three-valued logic"}`
      ];
      if (data.counterexample) {
        lines.push(`Witness   : ${data.counterexample}`);
      }
      pre.textContent = lines.join("\n");
      els.traceBody.appendChild(pre);
      els.traceWrap.classList.remove("hidden");
    } else if (data.command === "automata" && Array.isArray(data.rows)) {
      els.traceTitle.textContent = `64-cell trajectory (${data.mode}, ${data.steps} steps, seed ${data.seedHex})`;
      const grid = document.createElement("div");
      grid.className = "ca-grid";
      data.rows.forEach((rowBits) => {
        const rowEl = document.createElement("div");
        rowEl.className = "ca-row";
        for (let i = 0; i < rowBits.length; i += 1) {
          const cell = document.createElement("span");
          cell.className = rowBits[i] === "1" ? "ca-cell on" : "ca-cell";
          rowEl.appendChild(cell);
        }
        grid.appendChild(rowEl);
      });
      els.traceBody.appendChild(grid);
      els.traceWrap.classList.remove("hidden");
    } else if (data.command === "circuit" && Array.isArray(data.inputGates)) {
      els.traceTitle.textContent = "Gate sequence before and after pre-unroll cancellation";
      const flow = document.createElement("div");
      flow.className = "gate-flow";

      const beforeRow = document.createElement("div");
      beforeRow.className = "gate-track";
      const beforeLbl = document.createElement("span");
      beforeLbl.className = "field-label";
      beforeLbl.textContent = `Input (${data.inputGates.length} gates):`;
      beforeRow.appendChild(beforeLbl);
      data.inputGates.forEach((g) => {
        const chip = document.createElement("span");
        const is3q = g.startsWith("CCX") || g.startsWith("CSWAP");
        chip.className = is3q ? "gate-chip gate-3q" : "gate-chip";
        chip.textContent = g;
        beforeRow.appendChild(chip);
      });

      const afterRow = document.createElement("div");
      afterRow.className = "gate-track";
      const afterLbl = document.createElement("span");
      afterLbl.className = "field-label";
      afterLbl.textContent = `After pass (${data.optimizedGates.length} gates):`;
      afterRow.appendChild(afterLbl);
      if (data.optimizedGates.length === 0) {
        const idChip = document.createElement("span");
        idChip.className = "gate-chip gate-opt";
        idChip.textContent = "Identity (0 gates)";
        afterRow.appendChild(idChip);
      } else {
        data.optimizedGates.forEach((g) => {
          const chip = document.createElement("span");
          chip.className = "gate-chip gate-opt";
          chip.textContent = g;
          afterRow.appendChild(chip);
        });
      }

      flow.appendChild(beforeRow);
      flow.appendChild(afterRow);
      els.traceBody.appendChild(flow);
      els.traceWrap.classList.remove("hidden");
    } else if (data.command === "ifc" && Array.isArray(data.trace)) {
      els.traceTitle.textContent = `Delegated MCP & archive trace (${data.scenario})`;
      const ol = document.createElement("ol");
      ol.className = "phase-list";
      data.trace.forEach((stepText) => {
        const li = document.createElement("li");
        li.textContent = stepText;
        ol.appendChild(li);
      });
      els.traceBody.appendChild(ol);
      els.traceWrap.classList.remove("hidden");
    } else if (data.command === "pipeline" && Array.isArray(data.stages)) {
      els.traceTitle.textContent = `5-stage pipeline Merkle trace (${data.merkleRootSha256.slice(0, 16)}...)`;
      const ol = document.createElement("ol");
      ol.className = "phase-list";
      data.stages.forEach((stepText) => {
        const li = document.createElement("li");
        li.textContent = stepText;
        ol.appendChild(li);
      });
      els.traceBody.appendChild(ol);
      els.traceWrap.classList.remove("hidden");
    }
  }

  function renderDomainResult(data) {
    els.naiveSummary.textContent = data.naive?.summary || "";
    els.checkedSummary.textContent = data.verified?.summary || "";

    switch (data.command) {
      case "crypto": {
        const hasLeak = !data.naive.equal || data.naive.timingLeak;
        setTag(
          els.naiveTag,
          els.naiveCard,
          hasLeak ? "Early-return timing leak" : "Matched (branching loop)",
          hasLeak ? "red" : "amber"
        );
        setTag(els.checkedTag, els.checkedCard, "Full-length branchless fold", "teal");
        renderKvGrid(els.naiveMetrics, [
          ["Secret bytes read", `${data.naive.bytesInspected} / ${data.totalBytes}`],
          ["Stopped at byte", data.naive.stopByteIndex === null ? "none" : `index ${data.naive.stopByteIndex}`],
          ["Candidate length", `${data.candidateLength} B`],
          ["Equal result", data.naive.equal ? "true" : "false"]
        ]);
        renderKvGrid(els.checkedMetrics, [
          ["Secret bytes folded", `${data.verified.bytesInspected} / ${data.totalBytes}`],
          ["Equal result", data.verified.equal ? "true (1)" : "false (0)"],
          ["Secret all zero", data.verified.secretIsAllZero ? "true" : "false"],
          ["Barrett(32000)", `${data.verified.mlKemBarrett32000} (mod 3329)`]
        ]);
        break;
      }
      case "gpu_alloc": {
        setTag(
          els.naiveTag,
          els.naiveCard,
          data.naive.pageConflicts > 0
            ? `${data.naive.pageConflicts} page conflict(s)`
            : "0 conflicts on sample",
          data.naive.pageConflicts > 0 ? "red" : "amber"
        );
        setTag(
          els.checkedTag,
          els.checkedCard,
          data.verified.pageConflicts === 0
            ? "0 conflicts, 1 drained block"
            : `${data.verified.pageConflicts} conflict(s) (check off)`,
          data.verified.pageConflicts === 0 ? "teal" : "amber"
        );
        renderKvGrid(els.naiveMetrics, [
          ["Granularity page", `${data.granularity} B`],
          ["Page conflicts", data.naive.pageConflicts],
          ["Allocations", data.naive.allocations.length]
        ]);
        renderKvGrid(els.checkedMetrics, [
          ["Page conflicts", data.verified.pageConflicts],
          ["Heap invariants", data.verified.invariantsOk ? "valid" : "violated"],
          [
            "Drained free list",
            data.verified.coalescedFreeBlocks === 1
              ? "1 block"
              : `${data.verified.coalescedFreeBlocks} blocks`
          ],
          ["Recovered bytes", `${data.verified.coalescedFreeBytes} B`]
        ]);
        break;
      }
      case "virtio": {
        const hasBug = data.naive.infiniteLoop || data.naive.oobSlot !== null;
        setTag(
          els.naiveTag,
          els.naiveCard,
          data.naive.infiniteLoop
            ? "Infinite descriptor loop"
            : data.naive.oobSlot !== null
              ? `Out-of-bounds slot ${data.naive.oobSlot}`
              : "Unbounded walk",
          hasBug ? "red" : "amber"
        );
        setTag(
          els.checkedTag,
          els.checkedCard,
          data.verified.accepted ? "Valid chain & DMA" : `Rejected: ${data.verified.verdict}`,
          "teal"
        );
        renderKvGrid(els.naiveMetrics, [
          ["Hops walked", data.naive.hopsExecuted],
          ["Infinite loop", data.naive.infiniteLoop ? "true (hung)" : "false"],
          ["Hop trace", data.naive.trace || "none"]
        ]);
        renderKvGrid(els.checkedMetrics, [
          ["Check result", data.verified.verdict],
          ["Checked hops", `${data.verified.validatedHops} (limit ${data.queueSize})`],
          ["DMA bounds valid", data.verified.dmaValid ? "true" : "false"]
        ]);
        break;
      }
      case "prob": {
        setTag(
          els.naiveTag,
          els.naiveCard,
          !data.coherent && data.naive.acceptedUnchecked
            ? "Accepted impossible joint"
            : "Assumes independence",
          !data.coherent ? "red" : "amber"
        );
        setTag(
          els.checkedTag,
          els.checkedCard,
          data.coherent ? "Consistent joint bounds" : "Contradiction caught",
          "teal"
        );
        renderKvGrid(els.naiveMetrics, [
          ["Assumed P(A)*P(B)", data.naive.assumedIndependentProduct.toFixed(4)],
          ["Candidate P(A,B)", data.candidatePAB],
          ["Range [0,1] check", data.naive.acceptedUnchecked ? "accepted" : "rejected"]
        ]);
        renderKvGrid(els.checkedMetrics, [
          ["Frechet [L, U]", data.verified.frechetBounds],
          ["P(B | A) bounds", data.conditionalEnvelope],
          ["Candidate P(B | A)", data.candidateConditional],
          ["Joint consistent", data.coherent ? "true" : "false (refuted)"]
        ]);
        break;
      }
      case "storage": {
        setTag(
          els.naiveTag,
          els.naiveCard,
          data.naive.corrupted ? "Writeback or log corrupted" : "Clean baseline",
          data.naive.corrupted ? "red" : "amber"
        );
        setTag(els.checkedTag, els.checkedCard, `Invariants kept (${data.verified.status})`, "teal");
        renderKvGrid(els.naiveMetrics, [
          ["Final version", `v = ${data.naive.finalVersion}`],
          ["Rejected dirty lost", data.naive.dirtyLost ? "true (lost write)" : "false"],
          ["Outcome", data.naive.corrupted ? "corrupted" : "clean"]
        ]);
        renderKvGrid(els.checkedMetrics, [
          ["Final version", `v = ${data.verified.finalVersion}`],
          ["Rejected dirty bit", data.verified.dirtyPreservedOnReject ? "preserved" : "lost"],
          ["Saga replay state", data.verified.sagaStatus],
          ["Monotonic unwind", data.verified.unwinding ? "true" : "false"]
        ]);
        break;
      }
      case "sql": {
        setTag(
          els.naiveTag,
          els.naiveCard,
          data.sound ? "Applied without schema check" : "Wrong rows on NULL",
          data.sound ? "amber" : "red"
        );
        setTag(
          els.checkedTag,
          els.checkedCard,
          data.sound ? `Sound (${data.assignmentsChecked}/27 Kleene)` : "Blocked unsafe rewrite",
          "teal"
        );
        renderKvGrid(els.naiveMetrics, [
          ["Rewrite rule", data.ruleId],
          ["Ignores nullability", "true"],
          ["3VL mismatches", data.mismatches]
        ]);
        renderKvGrid(els.checkedMetrics, [
          ["3^k assignments", data.assignmentsChecked],
          ["3VL verdict", data.sound ? "sound" : "unsound"],
          ["Schema gate allows", data.verified.schemaGateAllowed ? "true" : "false"]
        ]);
        break;
      }
      case "automata": {
        setTag(els.naiveTag, els.naiveCard, `${data.naive.collisions} state collisions`, "amber");
        setTag(
          els.checkedTag,
          els.checkedCard,
          data.mode === "reversible" ? "0-bit round-trip error" : "0 light-cone violations",
          "teal"
        );
        renderKvGrid(els.naiveMetrics, [
          ["10-cell collisions", data.naive.collisions],
          ["Time-reversible", "false (prior state lost)"],
          ["Bits erased / step", data.bitsErasedPerStep.toFixed(4)]
        ]);
        renderKvGrid(els.checkedMetrics, [
          ["Light-cone errors", data.lightConeViolations],
          [
            "1D round-trip",
            data.roundTripHammingError === null ? "n/a (first-order)" : `${data.roundTripHammingError} bits`
          ],
          [
            "2D HPP round-trip",
            data.hppRoundTripHammingError === undefined ? "n/a" : `${data.hppRoundTripHammingError} bits`
          ]
        ]);
        break;
      }
      case "circuit": {
        setTag(
          els.naiveTag,
          els.naiveCard,
          `${data.naiveUnrolled1q2qGates} unrolled 1q/2q gates`,
          data.unrolledGatesSaved > 0 ? "amber" : "teal"
        );
        setTag(
          els.checkedTag,
          els.checkedCard,
          `${data.verifiedUnrolled1q2qGates} gates (${data.unrolledGatesSaved} saved)`,
          "teal"
        );
        renderKvGrid(els.naiveMetrics, [
          ["Input gates", data.inputGateCount],
          ["3-qubit gates unrolled", data.input3qGates],
          ["Unrolled 1q/2q count", data.naiveUnrolled1q2qGates]
        ]);
        renderKvGrid(els.checkedMetrics, [
          ["Remaining gates", data.optimizedGateCount],
          ["Unrolled 1q/2q count", data.verifiedUnrolled1q2qGates],
          ["1q/2q gates saved", data.unrolledGatesSaved],
          ["8-qubit 256x256 unitary", data.verified.truthTable256Verified ? "exact match" : "mismatch"]
        ]);
        break;
      }
      case "ifc": {
        const blockedBug = !data.verified.mcpExecuted || !data.verified.archiveAccepted;
        setTag(
          els.naiveTag,
          els.naiveCard,
          blockedBug ? "Exfiltration or symlink missed" : "Authorized baseline",
          blockedBug ? "red" : "amber"
        );
        setTag(
          els.checkedTag,
          els.checkedCard,
          `${data.verified.verdict} & archive checked`,
          "teal"
        );
        renderKvGrid(els.naiveMetrics, [
          ["MCP call allowed", data.naive.mcpAllowed ? "true" : "false"],
          ["Entry-only archive", data.naive.archiveAccepted ? "accepted" : "rejected"],
          ["Symlink target", data.symlinkTarget]
        ]);
        renderKvGrid(els.checkedMetrics, [
          ["Monitor verdict", data.verified.verdict],
          ["Root taint label", data.verified.rootLabel],
          ["Archive check", data.verified.archiveVerdict]
        ]);
        break;
      }
      case "cps": {
        const caughtFloatOrJam =
          (data.naive.floatPsdAccepted && !data.verified.psdCertified) ||
          (data.naive.perAxisBoxAccepted && !data.verified.whitneyNoJamming);
        setTag(
          els.naiveTag,
          els.naiveCard,
          caughtFloatOrJam ? "Accepted false-PSD or jam" : "Within float box",
          caughtFloatOrJam ? "red" : "amber"
        );
        setTag(
          els.checkedTag,
          els.checkedCard,
          data.verified.psdCertified && data.verified.whitneyNoJamming
            ? "Exact QRat SOS & safe margin"
            : "Exact QRat refutation",
          "teal"
        );
        renderKvGrid(els.naiveMetrics, [
          ["Dimension", `${data.dimension}x${data.dimension}`],
          ["Float 1e-5 PSD", data.naive.floatPsdAccepted ? "accepted" : "rejected"],
          ["Per-axis box", data.naive.perAxisBoxAccepted ? "accepted" : "rejected"]
        ]);
        renderKvGrid(els.checkedMetrics, [
          ["Exact QRat PSD", data.verified.psdCertified ? "certified" : "refuted"],
          ["Pivots / fault", data.verified.pivots],
          ["x^T G x witness", data.verified.quadraticForm],
          [
            "Whitney margin",
            `${data.verified.whitneyMargin} (${data.verified.whitneyNoJamming ? "no jam" : "jams"})`
          ]
        ]);
        break;
      }
      case "pipeline": {
        setTag(els.naiveTag, els.naiveCard, "4 boundary bypasses", "red");
        setTag(els.checkedTag, els.checkedCard, "5/5 stages Merkle-sealed", "teal");
        renderKvGrid(els.naiveMetrics, [
          ["Stages bypassed", data.naive.stagesBypassed],
          ["Merkle audit", "none"]
        ]);
        renderKvGrid(els.checkedMetrics, [
          ["Stages passed", `${data.verified.stagesPassed} / 5`],
          ["Merkle SHA-256", `${data.merkleRootSha256.slice(0, 16)}...`]
        ]);
        break;
      }
      default:
        break;
    }

    renderTraceSection(data);
    syncCrossSuiteLinks(data.command || activeDomainId, data);
  }

  function runCurrentDomainInWasm() {
    const spec = currentDomainSpec();
    const values = readFormValues(spec);
    const payload = spec.serialize(values);

    try {
      const { parsed, elapsedMs } = invokeWasmProtocol(payload);
      els.rawWasmJson.textContent = JSON.stringify(parsed, null, 2);
      const ms = Math.max(0.1, elapsedMs).toFixed(1);
      els.wasmTiming.textContent = `Ran in ${ms} ms in WebAssembly`;

      if (!parsed.ok) {
        showLabError(parsed.error || "WebAssembly kernel rejected input.");
        return;
      }
      showLabError("");
      renderDomainResult(parsed);
    } catch (err) {
      showLabError(`WebAssembly execution failed: ${err.message}`);
    }
  }

  /* Section 2: Full 361,869-check suite in browser */
  function runBrowserSelfTest() {
    if (!wasmApi) {
      return;
    }
    try {
      const { parsed, elapsedMs } = invokeWasmProtocol("self_test");
      if (!parsed.ok) {
        showLabError(parsed.error || "Self-test returned an error.");
        return;
      }
      const totalFormatted = Number(parsed.totalChecks).toLocaleString("en-US");
      const ms = Math.max(0.1, elapsedMs).toFixed(1);
      els.suiteStatus.textContent = `${totalFormatted} checks passed across ${parsed.domainsVerified} crates in ${ms} ms`;

      els.suiteTbody.textContent = "";
      parsed.domains.forEach((d) => {
        const tr = document.createElement("tr");
        const label = SUITE_LABELS[d.domain] || d.domain;
        const cells = [
          label,
          d.rustCrate,
          Number(d.checks).toLocaleString("en-US"),
          d.passed ? "Pass" : "Fail",
          d.detail
        ];
        cells.forEach((val, idx) => {
          const td = document.createElement("td");
          if (idx === 2) {
            td.className = "num";
          } else if (idx === 3) {
            td.className = d.passed ? "status-ok" : "status-bad";
          }
          td.textContent = val;
          tr.appendChild(td);
        });
        els.suiteTbody.appendChild(tr);
      });

      els.suiteTfootRow.textContent = "";
      const footCells = [
        "Total",
        "10 workspace crates",
        totalFormatted,
        parsed.allPassed ? "Pass" : "Fail",
        `Executed in ${ms} ms in WebAssembly (${wasmApi.sizeKb} KB binary, 0 unsafe blocks)`
      ];
      footCells.forEach((val, idx) => {
        const td = document.createElement("td");
        if (idx === 2) {
          td.className = "num";
        } else if (idx === 3) {
          td.className = parsed.allPassed ? "status-ok" : "status-bad";
        }
        td.textContent = val;
        els.suiteTfootRow.appendChild(td);
      });

      els.suiteTableWrap.classList.remove("hidden");
    } catch (err) {
      els.suiteStatus.textContent = `Suite failed: ${err.message}`;
    }
  }

  /* Section 3: 436-theorem Lean 4.36.0 table browser */
  function scopedTheorems() {
    if (els.selectVisibility.value === "public") {
      return allTheorems.filter((t) => t.visibility === "public");
    }
    return allTheorems;
  }

  function filteredTheorems() {
    const base = scopedTheorems();
    const byLib =
      activeLibrary === "All" ? base : base.filter((t) => t.library === activeLibrary);
    const q = els.theoremSearch.value.trim().toLowerCase();
    if (!q) {
      return byLib;
    }
    return byLib.filter(
      (t) =>
        t.name.toLowerCase().includes(q) ||
        (t.qualifiedName && t.qualifiedName.toLowerCase().includes(q)) ||
        t.file.toLowerCase().includes(q) ||
        t.library.toLowerCase().includes(q) ||
        t.signaturePreview.toLowerCase().includes(q)
    );
  }

  function renderLibraryFilters() {
    els.libraryFilters.textContent = "";
    LIBRARY_FILTERS.forEach((lib) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = lib.id === activeLibrary ? "tab-btn active" : "tab-btn";
      btn.textContent = lib.label;
      btn.addEventListener("click", () => {
        activeLibrary = lib.id;
        visibleTheoremLimit = THEOREM_PAGE_SIZE;
        renderLibraryFilters();
        renderTheoremRows();
      });
      els.libraryFilters.appendChild(btn);
    });
  }

  function renderTheoremRows() {
    const matches = filteredTheorems();
    const slice = matches.slice(0, visibleTheoremLimit);
    els.theoremCount.textContent = `Showing ${slice.length} of ${matches.length}`;

    els.theoremTbody.textContent = "";
    slice.forEach((thm) => {
      const tr = document.createElement("tr");
      const href = `${GITHUB_BLOB_BASE}lean/${thm.file}#L${thm.line}`;

      const tdName = document.createElement("td");
      const nameLink = document.createElement("a");
      nameLink.href = href;
      nameLink.target = "_blank";
      nameLink.rel = "noopener noreferrer";
      nameLink.textContent = thm.qualifiedName || thm.name;
      tdName.appendChild(nameLink);

      const tdLib = document.createElement("td");
      tdLib.className = "nowrap-cell";
      tdLib.textContent =
        thm.visibility === "private" ? `${thm.library} (private)` : thm.library;

      const tdSrc = document.createElement("td");
      tdSrc.className = "nowrap-cell";
      const srcLink = document.createElement("a");
      srcLink.href = href;
      srcLink.target = "_blank";
      srcLink.rel = "noopener noreferrer";
      srcLink.textContent = `${thm.file}#L${thm.line}`;
      tdSrc.appendChild(srcLink);

      const tdSig = document.createElement("td");
      tdSig.className = "stmt-cell";
      tdSig.textContent = thm.signaturePreview;

      tr.appendChild(tdName);
      tr.appendChild(tdLib);
      tr.appendChild(tdSrc);
      tr.appendChild(tdSig);
      els.theoremTbody.appendChild(tr);
    });

    if (matches.length > visibleTheoremLimit) {
      els.btnMoreTheorems.textContent = `Show more theorems (${matches.length - visibleTheoremLimit} remaining)`;
      els.btnMoreTheorems.classList.remove("hidden");
    } else {
      els.btnMoreTheorems.classList.add("hidden");
    }
  }

  async function initTheoremBrowser() {
    try {
      const res = await fetch("./theorems.json");
      if (!res.ok) {
        throw new Error(`HTTP ${res.status}`);
      }
      allTheorems = await res.json();
      renderLibraryFilters();
      renderTheoremRows();
    } catch (err) {
      els.theoremCount.textContent = `Could not load theorems.json (${err.message})`;
    }
  }

  function bindEvents() {
    els.labForm.addEventListener("submit", (ev) => {
      ev.preventDefault();
      runCurrentDomainInWasm();
    });

    els.btnPresetFailing.addEventListener("click", () => {
      applyPreset(currentDomainSpec().failingPreset);
    });

    els.btnPresetValid.addEventListener("click", () => {
      applyPreset(currentDomainSpec().validPreset);
    });

    els.btnRunSuite.addEventListener("click", runBrowserSelfTest);

    els.selectVisibility.addEventListener("change", () => {
      visibleTheoremLimit = THEOREM_PAGE_SIZE;
      renderTheoremRows();
    });

    els.theoremSearch.addEventListener("input", () => {
      visibleTheoremLimit = THEOREM_PAGE_SIZE;
      renderTheoremRows();
    });

    els.btnMoreTheorems.addEventListener("click", () => {
      visibleTheoremLimit += THEOREM_PAGE_SIZE;
      renderTheoremRows();
    });
  }

  function initOfflinePwa() {
    const installBtn = document.getElementById("install-pwa");
    let deferredPrompt = null;
    if (installBtn) {
      window.addEventListener("beforeinstallprompt", (ev) => {
        ev.preventDefault();
        deferredPrompt = ev;
        installBtn.hidden = false;
      });
      window.addEventListener("appinstalled", () => {
        deferredPrompt = null;
        installBtn.hidden = true;
      });
      installBtn.addEventListener("click", () => {
        if (!deferredPrompt) {
          return;
        }
        const promptEvent = deferredPrompt;
        deferredPrompt = null;
        installBtn.hidden = true;
        promptEvent.prompt();
      });
    }
    if ("serviceWorker" in navigator && window.self === window.top) {
      navigator.serviceWorker.register("./sw.js", { scope: "./" }).catch(() => {});
    }
  }

  function initStackIntegrationTabs() {
    const codeEl = document.getElementById("vstack-code");
    const copyBtn = document.getElementById("btn-copy-vstack");
    const tabs = document.querySelectorAll(".stack-tab");
    if (!codeEl || !tabs.length) {
      return;
    }
    const snippets = {
      rust: [
        'vericore = { git = "https://github.com/zuhalsicim/vericore", tag = "v1.1.1" }',
        "",
        "use vericore::virtio::CheckedMmioRegion; // 32 Lean 4.36.0 theorems, zero u64::MAX wraparound",
        "assert!(!CheckedMmioRegion::new(0x1000, 256, false).unwrap().contains_access(u64::MAX - 3, 8, false));"
      ].join("\n"),
      cpp: [
        '#include "vericore.h"  // Zero-unsafe C11 / C++20 byte-buffer & scalar FFI',
        "",
        "assert(vericore_ffi_mmio_contains_access(0x1000, 256, 0, UINT64_MAX - 3, 8, 0) == 0);",
        'std::string json = vericore::invoke("cps\\n1, 1; 1, 999999/1000000\\n1/5\\n10\\n5\\n2\\n6");'
      ].join("\n"),
      lean: [
        "# Drop into GitHub Actions / Lake CI (Math, Inc. / BAIF / Pereq hax / Epoch AI):",
        "vericore certify --lean-dir . --format sarif --output vericore-audit.sarif",
        "# Rejects sorry, Classical.choice, ofReduceBool, trustCompiler, @[extern], @[implemented_by], @[csimp]"
      ].join("\n"),
      physdeck: [
        "# Closed loop: Python runtime check -> VeriCore exact rational LDLT -> PhysDeck visual wedge trace",
        "from invaria.adapters.cps import certify_polynomial_lyapunov",
        "cert = certify_polynomial_lyapunov(v_gram, neg_vdot_gram)",
        'cert.emit_lean4("Plant.lean") if cert.verified else cert.to_physdeck_trace("wedge.json")'
      ].join("\n")
    };
    tabs.forEach((btn) => {
      btn.addEventListener("click", () => {
        const key = btn.getAttribute("data-vstack") || "rust";
        if (snippets[key]) {
          codeEl.textContent = snippets[key];
          tabs.forEach((b) => b.classList.toggle("active", b === btn));
        }
      });
    });
    if (copyBtn && navigator.clipboard && typeof navigator.clipboard.writeText === "function") {
      copyBtn.addEventListener("click", () => {
        navigator.clipboard.writeText(codeEl.textContent || "").then(() => {
          const orig = copyBtn.textContent;
          copyBtn.textContent = "Copied";
          setTimeout(() => {
            copyBtn.textContent = orig;
          }, 1800);
        }).catch(() => {});
      });
    }
  }

  function boot() {
    initTheme();
    initOfflinePwa();
    initStackIntegrationTabs();
    const hashSpec = resolveDomainFromHash();
    if (hashSpec) {
      activeDomainId = hashSpec.id;
    }
    const initialSpec = hashSpec || DOMAIN_SPECS[0];
    renderDomainTabs();
    mountDomainSpec(initialSpec, initialSpec.failingPreset);
    syncCrossSuiteLinks(initialSpec.id, null);
    bindEvents();
    window.addEventListener("hashchange", () => {
      const nextSpec = resolveDomainFromHash();
      if (nextSpec && nextSpec.id !== activeDomainId) {
        activeDomainId = nextSpec.id;
        renderDomainTabs();
        mountDomainSpec(nextSpec, nextSpec.failingPreset);
        syncCrossSuiteLinks(nextSpec.id, null);
        if (wasmApi) {
          runCurrentDomainInWasm();
        }
      }
    });
    initWasm();
    initTheoremBrowser();
  }

  boot();
})();
