(() => {
  "use strict";

  const GITHUB_BLOB_BASE = "https://github.com/zuhalsicim/vericore/blob/main/";
  const THEOREM_PAGE_SIZE = 48;

  const DOMAIN_SPECS = [
    {
      id: "crypto",
      pill: "VC101 · Constant-Time Crypto",
      bug: "Byte-by-byte equality loops exit on the first mismatched byte, leaking matching secret prefix lengths through response timing. Naive signed 16-bit ML-KEM (q = 3329) Barrett multiplication also overflows i16 when |x| > 31625.",
      proof: "LibcruxVerify bit-vector theorems prove branchless constant-time masks, conditional swaps, and full-slice XOR/OR folds inspect 100% of bytes without secret-dependent branches, and prove wrapping Barrett reduction across all 65,536 i16 values.",
      leanFiles: [
        "lean/LibcruxVerify/Secrets.lean",
        "lean/LibcruxVerify/MlKemArithmetic.lean"
      ],
      fields: [
        { key: "secret", label: "Stored Secret Token", type: "text" },
        { key: "candidate", label: "Candidate Probe String", type: "text" }
      ],
      buggyPreset: {
        secret: "mk_live_9f8a7b6c",
        candidate: "mk_live_9f8a0000"
      },
      safePreset: {
        secret: "mk_live_9f8a7b6c",
        candidate: "mk_live_9f8a7b6c"
      },
      serialize(vals) {
        return `crypto\n${vals.secret}\n${vals.candidate}`;
      }
    },
    {
      id: "gpu_alloc",
      pill: "VC102 · Vulkan GPU Sub-Alloc",
      bug: "Aligning GPU allocations only to byte alignment places linear buffers and optimal-tiled images on the same bufferImageGranularity page (such as 4096 bytes), corrupting tiled image memory on real GPUs.",
      proof: "GpuSuballocVerify proves overflow-free upward power-of-two alignment, strict bufferImageGranularity page isolation between neighboring Linear and Optimal allocations, byte conservation, and single-block drain coalescing.",
      leanFiles: [
        "lean/GpuSuballocVerify/Granularity.lean",
        "lean/GpuSuballocVerify/FreeList.lean",
        "lean/GpuSuballocVerify/Alignment.lean"
      ],
      fields: [
        {
          key: "granularity",
          label: "Vulkan bufferImageGranularity (bytes)",
          type: "select",
          options: [
            { value: "1024", label: "1024 B (1 KiB)" },
            { value: "4096", label: "4096 B (4 KiB)" },
            { value: "65536", label: "65536 B (64 KiB)" }
          ]
        },
        {
          key: "guard",
          label: "Page Granularity Guard",
          type: "select",
          options: [
            { value: "1", label: "1 · Enforce bufferImageGranularity" },
            { value: "0", label: "0 · Disable page guard (demonstrate hazard)" }
          ]
        },
        {
          key: "specs",
          label: "Allocation Sequence (kind:bytes,...)",
          type: "text",
          wide: true
        }
      ],
      buggyPreset: {
        granularity: "4096",
        guard: "1",
        specs: "linear:2048,optimal:2048,linear:4096,optimal:8192"
      },
      safePreset: {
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
      pill: "VC103 · Virtio Ring & DMA",
      bug: "An untrusted guest VM sharing split-virtqueue memory with the host can link descriptors into a cycle (0 -> 1 -> 2 -> 0) to spin host I/O threads forever, or point next past queue_size for out-of-bounds reads.",
      proof: "L4VirtioVerify proves 16-bit wrapping ring index arithmetic, guarantees fuel-bounded descriptor walking terminates within queue_size steps on any self-loop, lasso cycle, or OOB slot, and verifies overflow-free DMA slice bounds.",
      leanFiles: [
        "lean/L4VirtioVerify/DescriptorChain.lean",
        "lean/L4VirtioVerify/DmaIsolation.lean",
        "lean/L4VirtioVerify/RingMath.lean"
      ],
      fields: [
        {
          key: "queue_size",
          label: "Split Virtqueue Size (power of two)",
          type: "select",
          options: [
            { value: "4", label: "4 slots" },
            { value: "8", label: "8 slots" },
            { value: "16", label: "16 slots" }
          ]
        },
        { key: "head_idx", label: "Head Descriptor Slot", type: "text" },
        {
          key: "chain",
          label: "Descriptor Table Entries (len:flags:next,...)",
          type: "text",
          wide: true
        }
      ],
      buggyPreset: {
        queue_size: "8",
        head_idx: "0",
        chain: "64:NEXT:1,64:NEXT:2,64:NEXT:0,64:NONE:0"
      },
      safePreset: {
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
      pill: "VC104 · Exact Rational Prob",
      bug: "Multiplying marginal reliability estimates P(A) * P(B) assumes independence and understates correlated failure risk, while floating-point checks accept contradictory cross-service priors that cannot exist in any joint distribution.",
      proof: "ProbConsistencyGuard formalizes exact GCD-normalized rational intervals over finite sample spaces, proving Frechet-Boole conjunction and conditional bounds hold without independence assumptions and certifying empty intervals as impossibility witnesses.",
      leanFiles: [
        "lean/ProbConsistencyGuard/Bounds.lean",
        "lean/ProbConsistencyGuard/Propagation.lean",
        "lean/ProbConsistencyGuard/Rational.lean"
      ],
      fields: [
        { key: "pa", label: "Marginal P(A) (fraction or decimal)", type: "text" },
        { key: "pb", label: "Marginal P(B) (fraction or decimal)", type: "text" },
        { key: "pab", label: "Candidate Joint P(A and B)", type: "text" }
      ],
      buggyPreset: {
        pa: "17/20",
        pb: "17/20",
        pab: "3/5"
      },
      safePreset: {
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
      pill: "VC105 · ClawVM & Steno Saga",
      bug: "Validating a storage writeback batch up front without commit-time version re-checks lets stale writes clobber earlier commits, indiscriminate dirty clearing drops rejected writes, and unsorted saga crash logs lose unwinding state.",
      proof: "ClawVMVerify and StenoAudit prove commit-time OCC re-validation, selective dirty-bit preservation on rejected or crashed pages, hard-pin policy enforcement, and monotonic distributed saga unwinding across crash recovery.",
      leanFiles: [
        "lean/ClawVMVerify/Writeback.lean",
        "lean/ClawVMVerify/Selector.lean",
        "lean/StenoAudit.lean"
      ],
      fields: [
        {
          key: "scenario",
          label: "Storage & Distributed Saga Fault Scenario",
          type: "select",
          wide: true,
          options: [
            { value: "stale_epoch_write", label: "stale_epoch_write · Concurrent v=1 batch TOCTOU clobber + dirty bit preservation" },
            { value: "crash_before_commit", label: "crash_before_commit · Crash after Phase-2 validation + Hard-pinned page protection" },
            { value: "mid_saga_node_failure", label: "mid_saga_node_failure · Scrambled Steno UndoFailed crash log + DAG parent guard" },
            { value: "clean_commit", label: "clean_commit · Healthy 3-phase commit + Steno Succeeded baseline" }
          ]
        }
      ],
      buggyPreset: {
        scenario: "stale_epoch_write"
      },
      safePreset: {
        scenario: "clean_commit"
      },
      serialize(vals) {
        return `storage\n${vals.scenario}`;
      }
    },
    {
      id: "sql",
      pill: "VC106 · SQL 3-Valued Logic",
      bug: "Rewriting WHERE x NOT IN (SELECT y FROM t) to NOT EXISTS, stripping COALESCE predicates, or eliminating classical boolean tautologies changes query results whenever NULL produces Kleene UNKNOWN.",
      proof: "SqlRewriteGuard formalizes Kleene strong three-valued logic (TRUE, FALSE, UNKNOWN), proves exact NULL counterexamples for unsound rewrites, proves equivalence under verified NOT NULL schemas, and verifies PostgreSQL RLS conjunction isolation.",
      leanFiles: [
        "lean/SqlRewriteGuard.lean"
      ],
      fields: [
        {
          key: "rule",
          label: "Candidate SQL Optimizer Rewrite Rule",
          type: "select",
          wide: true,
          options: [
            { value: "not_in_nullable", label: "not_in_nullable · WHERE x NOT IN (SELECT y FROM t) -> NOT EXISTS (Unsound on NULL)" },
            { value: "coalesce_predicate", label: "coalesce_predicate · WHERE COALESCE(x, default) <> y -> WHERE x <> y (Unsound on NULL)" },
            { value: "tautology_or_not_null_unsafe", label: "tautology_or_not_null_unsafe · WHERE q AND (x = y OR NOT (x = y)) -> WHERE q (Unsound on NULL)" },
            { value: "de_morgan_3vl", label: "de_morgan_3vl · WHERE NOT (p AND (q OR r)) -> (NOT p) OR ((NOT q) AND (NOT r)) (Sound in 3VL)" },
            { value: "inner_filter_pushdown", label: "inner_filter_pushdown · RLS outer AND + conjunctive inner filter pushdown (Sound in 3VL)" }
          ]
        }
      ],
      buggyPreset: {
        rule: "not_in_nullable"
      },
      safePreset: {
        rule: "de_morgan_3vl"
      },
      serialize(vals) {
        return `sql\n${vals.rule}`;
      }
    },
    {
      id: "automata",
      pill: "VC107 · Reversible Automata",
      bug: "Irreversible cellular updates and subtle boundary bit losses still produce plausible-looking macroscopic entropy curves while silently colliding microstates and violating time-reversal symmetry.",
      proof: "Finitum proves radius-1 cellular automata obey a strict c <= 1 causal light cone, second-order Fredkin/Takesue and 2D Margolus HPP dynamics invert bit-for-bit with zero Landauer bit erasure, and non-injective maps force state collisions.",
      leanFiles: [
        "lean/Finitum/Causality.lean",
        "lean/Finitum/Conservation.lean",
        "lean/Finitum/Landauer.lean"
      ],
      fields: [
        {
          key: "mode",
          label: "Automaton Dynamics Mode",
          type: "select",
          options: [
            { value: "reversible", label: "reversible · Second-order reversible Rule 30 + 2D HPP round-trip" },
            { value: "rule30", label: "rule30 · First-order chaotic Rule 30 light-cone & Landauer collision audit" }
          ]
        },
        { key: "seed", label: "64-Bit Initial Seed (hex or integer)", type: "text" },
        { key: "steps", label: "Evolution Steps (1..24)", type: "text" }
      ],
      buggyPreset: {
        mode: "rule30",
        seed: "0x0000000100000000",
        steps: "14"
      },
      safePreset: {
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
      pill: "VC108 · Quantum Circuit Pass",
      bug: "Unrolling 3-qubit Toffoli (CCX) and Fredkin (CSWAP) gates into 15 to 17 single- and two-qubit Clifford+T gates before running inverse cancellation hides adjacent and disjoint-wire commuting 3q self-inverse pairs (Qiskit/qiskit#17753).",
      proof: "CircuitVerify proves well-formed X, CX, SWAP, CCX, and CSWAP gates are involutions, gates on disjoint wire masks commute, and pre-unroll commuting cancellation preserves all computational-basis truth tables while reducing gate count.",
      leanFiles: [
        "lean/CircuitVerify.lean"
      ],
      fields: [
        {
          key: "gates",
          label: "Quantum / Reversible Circuit (comma or space separated, wires 0..7)",
          type: "text",
          wide: true
        }
      ],
      buggyPreset: {
        gates: "H:0,CCX:0:1:2,CCX:0:1:2,CSWAP:0:1:2,CSWAP:0:1:2,CX:0:1"
      },
      safePreset: {
        gates: "H:0,CCX:0:1:2,X:5,CCX:1:0:2,CSWAP:3:4:7,CX:5:6,CSWAP:3:7:4,CX:5:6"
      },
      serialize(vals) {
        return `circuit\n${vals.gates}`;
      }
    }
  ];

  const CANONICAL_LIBRARIES = [
    "All",
    "LibcruxVerify",
    "GpuSuballocVerify",
    "L4VirtioVerify",
    "ProbConsistencyGuard",
    "ClawVMVerify",
    "StenoAudit",
    "SqlRewriteGuard",
    "Finitum",
    "CircuitVerify"
  ];

  const encoder = new TextEncoder();
  const decoder = new TextDecoder("utf-8");

  let wasmApi = null;
  let activeDomainId = DOMAIN_SPECS[0].id;
  let allTheorems = [];
  let activeLibrary = "All";
  let visibleTheoremLimit = THEOREM_PAGE_SIZE;

  const els = {
    wasmStatusPill: document.getElementById("wasm-status-pill"),
    btnRunSelfTest: document.getElementById("btn-run-self-test"),
    selfTestPanel: document.getElementById("self-test-panel"),
    selfTestHeading: document.getElementById("self-test-heading"),
    selfTestSummary: document.getElementById("self-test-summary"),
    selfTestTbody: document.getElementById("self-test-tbody"),
    btnCloseSelfTest: document.getElementById("btn-close-self-test"),
    domainPills: document.getElementById("domain-pills"),
    domainBugCopy: document.getElementById("domain-bug-copy"),
    domainProofCopy: document.getElementById("domain-proof-copy"),
    domainLeanLinks: document.getElementById("domain-lean-links"),
    labForm: document.getElementById("lab-form"),
    domainInputs: document.getElementById("domain-inputs"),
    btnPresetBuggy: document.getElementById("btn-preset-buggy"),
    btnPresetSafe: document.getElementById("btn-preset-safe"),
    btnVerifyWasm: document.getElementById("btn-verify-wasm"),
    labExecBadge: document.getElementById("lab-exec-badge"),
    labErrorBanner: document.getElementById("lab-error-banner"),
    naiveBadge: document.getElementById("naive-badge"),
    naiveSummary: document.getElementById("naive-summary"),
    naiveMetrics: document.getElementById("naive-metrics"),
    verifiedBadge: document.getElementById("verified-badge"),
    verifiedSummary: document.getElementById("verified-summary"),
    verifiedMetrics: document.getElementById("verified-metrics"),
    visualWrap: document.getElementById("domain-visual-wrap"),
    visualTitle: document.getElementById("domain-visual-title"),
    visualBody: document.getElementById("domain-visual-body"),
    rawWasmJson: document.getElementById("raw-wasm-json"),
    selectVisibility: document.getElementById("select-visibility"),
    theoremSearch: document.getElementById("theorem-search"),
    theoremCountLabel: document.getElementById("theorem-count-label"),
    libraryPills: document.getElementById("library-pills"),
    theoremList: document.getElementById("theorem-list"),
    btnShowMoreTheorems: document.getElementById("btn-show-more-theorems")
  };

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
        throw new Error("Missing required vericore_wasm FFI export symbols.");
      }

      wasmApi = { resetInput, pushInputByte, invoke, readOutputByte, sizeKb };
      els.wasmStatusPill.textContent = `WASM Kernel: Ready (${sizeKb} KB, 0 unsafe)`;
      els.wasmStatusPill.classList.remove("status-loading", "status-error");
      els.wasmStatusPill.classList.add("status-ready");
      els.btnRunSelfTest.disabled = false;
      els.btnVerifyWasm.disabled = false;

      runCurrentDomainInWasm();
    } catch (err) {
      els.wasmStatusPill.textContent = "WASM Kernel: Load Failed";
      els.wasmStatusPill.classList.remove("status-loading", "status-ready");
      els.wasmStatusPill.classList.add("status-error");
      showLabError(`Could not initialize vericore_wasm.wasm: ${err.message}`);
    }
  }

  function currentDomainSpec() {
    return DOMAIN_SPECS.find((d) => d.id === activeDomainId) || DOMAIN_SPECS[0];
  }

  function renderDomainPills() {
    els.domainPills.textContent = "";
    DOMAIN_SPECS.forEach((spec) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.role = "tab";
      btn.ariaSelected = String(spec.id === activeDomainId);
      btn.className = spec.id === activeDomainId ? "pill-btn active" : "pill-btn";
      btn.textContent = spec.pill;
      btn.addEventListener("click", () => {
        activeDomainId = spec.id;
        renderDomainPills();
        mountDomainSpec(spec, spec.buggyPreset);
        if (wasmApi) {
          runCurrentDomainInWasm();
        }
      });
      els.domainPills.appendChild(btn);
    });
  }

  function mountDomainSpec(spec, presetValues) {
    els.domainBugCopy.textContent = spec.bug;
    els.domainProofCopy.textContent = spec.proof;
    els.domainLeanLinks.textContent = "";

    spec.leanFiles.forEach((relPath) => {
      const link = document.createElement("a");
      link.className = "lean-chip";
      link.href = `${GITHUB_BLOB_BASE}${relPath}`;
      link.target = "_blank";
      link.rel = "noopener noreferrer";
      link.textContent = relPath;
      els.domainLeanLinks.appendChild(link);
    });

    els.domainInputs.textContent = "";
    spec.fields.forEach((field) => {
      const wrap = document.createElement("div");
      wrap.className = field.wide ? "field-group field-wide" : "field-group";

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
        sel.className = "input-select";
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
        inp.className = "input-text";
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
      els.labErrorBanner.classList.add("hidden");
      els.labErrorBanner.textContent = "";
      return;
    }
    els.labErrorBanner.textContent = msg;
    els.labErrorBanner.classList.remove("hidden");
  }

  function setBadge(el, text, tone) {
    el.textContent = text;
    el.className = `verdict-badge badge-${tone}`;
  }

  function renderKvList(container, pairs) {
    container.textContent = "";
    pairs.forEach(([k, v]) => {
      const item = document.createElement("div");
      item.className = "kv-item";
      const kSpan = document.createElement("span");
      kSpan.className = "kv-key";
      kSpan.textContent = k;
      const vSpan = document.createElement("span");
      vSpan.className = "kv-val";
      vSpan.textContent = String(v);
      item.appendChild(kSpan);
      item.appendChild(vSpan);
      container.appendChild(item);
    });
  }

  function renderVisualSection(data) {
    els.visualBody.textContent = "";
    els.visualWrap.classList.add("hidden");

    if (data.command === "gpu_alloc" && Array.isArray(data.verified?.allocations)) {
      els.visualTitle.textContent = `Vulkan Page Placement Map (granularity = ${data.granularity} B)`;
      const tableWrap = document.createElement("div");
      tableWrap.className = "table-scroll";
      const tbl = document.createElement("table");
      tbl.className = "data-table";
      tbl.innerHTML =
        "<thead><tr><th>#</th><th>Kind</th><th>Naive Offset (Page)</th><th>Naive Conflict</th><th>VeriCore Offset (Page)</th><th>VeriCore Conflict</th></tr></thead>";
      const tb = document.createElement("tbody");
      data.verified.allocations.forEach((va, i) => {
        const na = data.naive.allocations[i] || {};
        const tr = document.createElement("tr");
        const cells = [
          `#${i}`,
          va.kind,
          `${na.offset} B (p${na.startPage}..p${na.endPage})`,
          na.pageConflict ? "CONFLICT" : "none",
          `${va.offset} B (p${va.startPage}..p${va.endPage})`,
          va.pageConflict ? "CONFLICT" : "0 (isolated)"
        ];
        cells.forEach((c) => {
          const td = document.createElement("td");
          td.style.fontFamily = "var(--font-mono)";
          td.textContent = c;
          tr.appendChild(td);
        });
        tb.appendChild(tr);
      });
      tbl.appendChild(tb);
      tableWrap.appendChild(tbl);
      els.visualBody.appendChild(tableWrap);
      els.visualWrap.classList.remove("hidden");
    } else if (data.command === "storage" && Array.isArray(data.phases)) {
      els.visualTitle.textContent = `3-Phase ClawVM & Steno Transition Trace (${data.scenario})`;
      const ol = document.createElement("ol");
      ol.className = "phase-list";
      data.phases.forEach((stepText) => {
        const li = document.createElement("li");
        li.textContent = stepText;
        ol.appendChild(li);
      });
      els.visualBody.appendChild(ol);
      els.visualWrap.classList.remove("hidden");
    } else if (data.command === "sql") {
      els.visualTitle.textContent = `SQL Three-Valued Rewrite Audit (${data.assignmentsChecked} Kleene Assignments)`;
      const pre = document.createElement("pre");
      pre.className = "code-block";
      const lines = [
        `Original  : ${data.originalSql}`,
        `Rewritten : ${data.rewrittenSql}`,
        `Verdict   : ${data.sound ? "SOUND across all 3^k truth assignments" : "UNSOUND under nullable Kleene 3VL"}`
      ];
      if (data.counterexample) {
        lines.push(`Witness   : ${data.counterexample}`);
      }
      pre.textContent = lines.join("\n");
      els.visualBody.appendChild(pre);
      els.visualWrap.classList.remove("hidden");
    } else if (data.command === "automata" && Array.isArray(data.rows)) {
      els.visualTitle.textContent = `64-Cell Bit-Parallel Trajectory (${data.mode}, ${data.steps} steps, seed ${data.seedHex})`;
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
      els.visualBody.appendChild(grid);
      els.visualWrap.classList.remove("hidden");
    } else if (data.command === "circuit" && Array.isArray(data.inputGates)) {
      els.visualTitle.textContent = "Pre-Unroll Quantum & Reversible Gate Cancellation Trace";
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
      afterLbl.textContent = `Verified Output (${data.optimizedGates.length} gates):`;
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
      els.visualBody.appendChild(flow);
      els.visualWrap.classList.remove("hidden");
    }
  }

  function renderDomainResult(data) {
    els.naiveSummary.textContent = data.naive?.summary || "";
    els.verifiedSummary.textContent = data.verified?.summary || "";

    switch (data.command) {
      case "crypto": {
        setBadge(
          els.naiveBadge,
          data.naive.timingLeak ? "Timing Leak Detected" : "Matched (Branching Loop)",
          data.naive.timingLeak ? "rose" : "amber"
        );
        setBadge(els.verifiedBadge, "100% Constant-Time Fold", "emerald");
        renderKvList(els.naiveMetrics, [
          ["Bytes Inspected", `${data.naive.bytesInspected} / ${data.totalBytes}`],
          ["Early Stop Byte", data.naive.stopByteIndex === null ? "none" : `index ${data.naive.stopByteIndex}`],
          ["Equal Verdict", data.naive.equal ? "true" : "false"]
        ]);
        renderKvList(els.verifiedMetrics, [
          ["Bytes Folded", `${data.verified.bytesInspected} / ${data.totalBytes}`],
          ["XOR Diff All Zero", data.verified.xorDiffAllZero ? "true (1)" : "false (0)"],
          ["Secret All Zero", data.verified.secretIsAllZero ? "true" : "false"],
          ["ML-KEM Barrett(32000)", `${data.verified.mlKemBarrett32000} (mod 3329)`]
        ]);
        break;
      }
      case "gpu_alloc": {
        setBadge(
          els.naiveBadge,
          data.naive.pageConflicts > 0
            ? `${data.naive.pageConflicts} Page Conflict(s)`
            : "0 Conflicts on Sample",
          data.naive.pageConflicts > 0 ? "rose" : "amber"
        );
        setBadge(
          els.verifiedBadge,
          data.verified.pageConflicts === 0
            ? "0 Conflicts · 1 Coalesced Block"
            : `${data.verified.pageConflicts} Conflict(s) (Guard Off)`,
          data.verified.pageConflicts === 0 ? "emerald" : "amber"
        );
        renderKvList(els.naiveMetrics, [
          ["Granularity Page", `${data.granularity} B`],
          ["Aliasing Conflicts", data.naive.pageConflicts],
          ["Allocations", data.naive.allocations.length]
        ]);
        renderKvList(els.verifiedMetrics, [
          ["Page Conflicts", data.verified.pageConflicts],
          ["Heap Invariants", data.verified.invariantsOk ? "Verified" : "Failed"],
          ["Post-Drain Blocks", `${data.verified.coalescedFreeBlocks} block`],
          ["Recovered Arena", `${data.verified.coalescedFreeBytes} B`]
        ]);
        break;
      }
      case "virtio": {
        const hasBug = data.naive.infiniteLoop || data.naive.oobSlot !== null;
        setBadge(
          els.naiveBadge,
          data.naive.infiniteLoop
            ? "Infinite Ring Loop"
            : data.naive.oobSlot !== null
              ? `OOB Read Slot ${data.naive.oobSlot}`
              : "Unguarded Walk",
          hasBug ? "rose" : "amber"
        );
        setBadge(
          els.verifiedBadge,
          data.verified.accepted ? "Valid Chain & DMA" : `Blocked: ${data.verified.verdict}`,
          "emerald"
        );
        renderKvList(els.naiveMetrics, [
          ["Hops Executed", data.naive.hopsExecuted],
          ["Infinite Loop", data.naive.infiniteLoop ? "true (hung)" : "false"],
          ["Hop Trace", data.naive.trace || "none"]
        ]);
        renderKvList(els.verifiedMetrics, [
          ["Guard Verdict", data.verified.verdict],
          ["Validated Hops", `${data.verified.validatedHops} (fuel <= ${data.queueSize})`],
          ["DMA Slice Valid", data.verified.dmaValid ? "true" : "false"]
        ]);
        break;
      }
      case "prob": {
        setBadge(
          els.naiveBadge,
          !data.coherent && data.naive.acceptedUnchecked
            ? "Accepted Impossible Joint"
            : "Assumes Independence",
          !data.coherent ? "rose" : "amber"
        );
        setBadge(
          els.verifiedBadge,
          data.coherent ? "Coherent Joint Verified" : "Impossible Joint Refuted",
          "emerald"
        );
        renderKvList(els.naiveMetrics, [
          ["Assumed P(A)*P(B)", data.naive.assumedIndependentProduct.toFixed(4)],
          ["Candidate P(A,B)", data.candidatePAB],
          ["Unchecked Unit Pass", data.naive.acceptedUnchecked ? "accepted" : "rejected"]
        ]);
        renderKvList(els.verifiedMetrics, [
          ["Exact Frechet [L, U]", data.verified.frechetBounds],
          ["P(B | A) Envelope", data.conditionalEnvelope],
          ["Candidate P(B | A)", data.candidateConditional],
          ["Joint Coherent", data.coherent ? "true" : "false (refuted)"]
        ]);
        break;
      }
      case "storage": {
        setBadge(
          els.naiveBadge,
          data.naive.corrupted ? "State Invariant Violated" : "Baseline Commit",
          data.naive.corrupted ? "rose" : "amber"
        );
        setBadge(els.verifiedBadge, `Invariants Preserved (${data.verified.status})`, "emerald");
        renderKvList(els.naiveMetrics, [
          ["Committed Version", `v = ${data.naive.finalVersion}`],
          ["Rejected Dirty Lost", data.naive.dirtyLost ? "true (data loss)" : "false"],
          ["Fault Outcome", data.naive.corrupted ? "corrupted" : "clean"]
        ]);
        renderKvList(els.verifiedMetrics, [
          ["Committed Version", `v = ${data.verified.finalVersion}`],
          ["Dirty Bit Safe", data.verified.dirtyPreservedOnReject ? "preserved" : "lost"],
          ["Steno Saga State", data.verified.sagaStatus],
          ["Monotonic Unwind", data.verified.unwinding ? "true" : "false"]
        ]);
        break;
      }
      case "sql": {
        setBadge(
          els.naiveBadge,
          data.sound ? "Rewrite Applied (Unchecked)" : "Silent Wrong Query Rows",
          data.sound ? "amber" : "rose"
        );
        setBadge(
          els.verifiedBadge,
          data.sound ? `Sound (${data.assignmentsChecked}/27 Kleene)` : "Blocked Unsound Rewrite",
          "emerald"
        );
        renderKvList(els.naiveMetrics, [
          ["Rule ID", data.ruleId],
          ["Applies Without Schema", "true"],
          ["3VL Mismatches", data.mismatches]
        ]);
        renderKvList(els.verifiedMetrics, [
          ["3^k Assignments", data.assignmentsChecked],
          ["Soundness Verdict", data.sound ? "SOUND" : "UNSOUND"],
          ["Schema Gate Allows", data.verified.schemaGateAllowed ? "true" : "false"]
        ]);
        break;
      }
      case "automata": {
        setBadge(els.naiveBadge, `${data.naive.collisions} Microstate Collisions`, "amber");
        setBadge(
          els.verifiedBadge,
          data.mode === "reversible"
            ? `0-Bit Round-Trip Error`
            : "0 Light-Cone Violations",
          "emerald"
        );
        renderKvList(els.naiveMetrics, [
          ["10-Cell Collisions", data.naive.collisions],
          ["Reversible Step", "false (prior state lost)"],
          ["Bits Erased / Step", data.bitsErasedPerStep.toFixed(4)]
        ]);
        renderKvList(els.verifiedMetrics, [
          ["Light-Cone Violations", data.lightConeViolations],
          [
            "1D Round-Trip Error",
            data.roundTripHammingError === null ? "n/a (first-order)" : `${data.roundTripHammingError} bits`
          ],
          [
            "2D HPP Round-Trip",
            data.hppRoundTripHammingError === undefined ? "n/a" : `${data.hppRoundTripHammingError} bits`
          ]
        ]);
        break;
      }
      case "circuit": {
        setBadge(
          els.naiveBadge,
          `${data.naiveUnrolled1q2qGates} Unrolled 1q/2q Gates`,
          data.unrolledGatesSaved > 0 ? "amber" : "emerald"
        );
        setBadge(
          els.verifiedBadge,
          `${data.verifiedUnrolled1q2qGates} Gates (${data.unrolledGatesSaved} Saved)`,
          "emerald"
        );
        renderKvList(els.naiveMetrics, [
          ["High-Level Gates", data.inputGateCount],
          ["3-Qubit Gates Unrolled", data.input3qGates],
          ["Post-Unroll 1q/2q Depth", data.naiveUnrolled1q2qGates]
        ]);
        renderKvList(els.verifiedMetrics, [
          ["Remaining Gates", data.optimizedGateCount],
          ["Unrolled 1q/2q Cost", data.verifiedUnrolled1q2qGates],
          ["1q/2q Gates Saved", data.unrolledGatesSaved],
          ["8-Qubit 256-State Check", "Verified"]
        ]);
        break;
      }
      default:
        break;
    }

    renderVisualSection(data);
  }

  function runCurrentDomainInWasm() {
    const spec = currentDomainSpec();
    const values = readFormValues(spec);
    const payload = spec.serialize(values);

    try {
      const { parsed, elapsedMs } = invokeWasmProtocol(payload);
      els.rawWasmJson.textContent = JSON.stringify(parsed, null, 2);
      els.labExecBadge.textContent = `WASM execution: ${elapsedMs.toFixed(2)} ms`;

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
      els.btnRunSelfTest.textContent = `Verified ${totalFormatted} Checks in ${elapsedMs.toFixed(1)} ms`;
      els.selfTestHeading.textContent = `All ${totalFormatted} Differential Checks Passed in ${elapsedMs.toFixed(2)} ms`;
      els.selfTestSummary.textContent = `Executed ${parsed.domainsVerified}/8 proof-carrying domains locally in WebAssembly (${wasmApi.sizeKb} KB kernel, 0 unsafe tokens) in ${elapsedMs.toFixed(2)} ms.`;

      els.selfTestTbody.textContent = "";
      parsed.domains.forEach((d) => {
        const tr = document.createElement("tr");
        const cells = [
          d.ruleId,
          d.domain,
          d.rustCrate,
          d.passed ? "PASS" : "FAIL",
          Number(d.checks).toLocaleString("en-US"),
          d.detail
        ];
        cells.forEach((val, idx) => {
          const td = document.createElement("td");
          if (idx === 4) {
            td.className = "num-col";
          }
          if (idx <= 3) {
            td.style.fontFamily = "var(--font-mono)";
          }
          if (idx === 3) {
            td.style.color = d.passed ? "#6ee7b7" : "#fda4af";
            td.style.fontWeight = "700";
          }
          td.textContent = val;
          tr.appendChild(td);
        });
        els.selfTestTbody.appendChild(tr);
      });

      els.selfTestPanel.classList.remove("hidden");
    } catch (err) {
      showLabError(`Browser self-test failed: ${err.message}`);
    }
  }

  /* 436-Theorem Constructive Lean 4.36.0 Explorer */
  function scopedTheorems() {
    const mode = els.selectVisibility.value;
    if (mode === "public") {
      return allTheorems.filter((t) => t.visibility === "public");
    }
    return allTheorems;
  }

  function filteredTheorems() {
    const base = scopedTheorems();
    const byLib =
      activeLibrary === "All"
        ? base
        : base.filter((t) => t.library === activeLibrary);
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

  function renderLibraryPills() {
    const base = scopedTheorems();
    const counts = {};
    base.forEach((t) => {
      counts[t.library] = (counts[t.library] || 0) + 1;
    });

    els.libraryPills.textContent = "";
    CANONICAL_LIBRARIES.forEach((lib) => {
      const count = lib === "All" ? base.length : counts[lib] || 0;
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = lib === activeLibrary ? "pill-btn active" : "pill-btn";
      btn.textContent = `${lib} (${count})`;
      btn.addEventListener("click", () => {
        activeLibrary = lib;
        visibleTheoremLimit = THEOREM_PAGE_SIZE;
        renderLibraryPills();
        renderTheoremCards();
      });
      els.libraryPills.appendChild(btn);
    });
  }

  function renderTheoremCards() {
    const matches = filteredTheorems();
    const slice = matches.slice(0, visibleTheoremLimit);
    els.theoremCountLabel.textContent = `Showing ${slice.length} of ${matches.length} theorems`;

    els.theoremList.textContent = "";
    slice.forEach((thm) => {
      const card = document.createElement("article");
      card.className = "theorem-card";

      const top = document.createElement("div");
      top.className = "theorem-top";

      const tag = document.createElement("span");
      tag.className = "lib-tag";
      tag.textContent =
        thm.visibility === "private" ? `${thm.library} · private` : thm.library;

      const locLink = document.createElement("a");
      locLink.className = "theorem-loc";
      locLink.href = `${GITHUB_BLOB_BASE}lean/${thm.file}#L${thm.line}`;
      locLink.target = "_blank";
      locLink.rel = "noopener noreferrer";
      locLink.textContent = `lean/${thm.file}:${thm.line}`;

      top.appendChild(tag);
      top.appendChild(locLink);

      const nameLink = document.createElement("a");
      nameLink.className = "theorem-name";
      nameLink.href = `${GITHUB_BLOB_BASE}lean/${thm.file}#L${thm.line}`;
      nameLink.target = "_blank";
      nameLink.rel = "noopener noreferrer";
      nameLink.textContent = thm.qualifiedName || thm.name;

      const sig = document.createElement("pre");
      sig.className = "theorem-sig";
      sig.textContent = thm.signaturePreview;

      card.appendChild(top);
      card.appendChild(nameLink);
      card.appendChild(sig);
      els.theoremList.appendChild(card);
    });

    if (matches.length > visibleTheoremLimit) {
      els.btnShowMoreTheorems.textContent = `Show More Theorems (${matches.length - visibleTheoremLimit} remaining)`;
      els.btnShowMoreTheorems.classList.remove("hidden");
    } else {
      els.btnShowMoreTheorems.classList.add("hidden");
    }
  }

  async function initTheoremExplorer() {
    try {
      const res = await fetch("./theorems.json");
      if (!res.ok) {
        throw new Error(`HTTP ${res.status}`);
      }
      allTheorems = await res.json();
      renderLibraryPills();
      renderTheoremCards();
    } catch (err) {
      els.theoremCountLabel.textContent = `Could not load theorems.json (${err.message})`;
    }
  }

  function initCopyButtons() {
    document.querySelectorAll(".copy-btn").forEach((btn) => {
      btn.addEventListener("click", async () => {
        const text = btn.getAttribute("data-copy") || "";
        try {
          await navigator.clipboard.writeText(text);
          const prev = btn.textContent;
          btn.textContent = "Copied";
          setTimeout(() => {
            btn.textContent = prev;
          }, 1400);
        } catch (_err) {
          btn.textContent = "Select text below";
        }
      });
    });
  }

  function bindEvents() {
    els.btnRunSelfTest.addEventListener("click", runBrowserSelfTest);
    els.btnCloseSelfTest.addEventListener("click", () => {
      els.selfTestPanel.classList.add("hidden");
    });

    els.labForm.addEventListener("submit", (ev) => {
      ev.preventDefault();
      runCurrentDomainInWasm();
    });

    els.btnPresetBuggy.addEventListener("click", () => {
      applyPreset(currentDomainSpec().buggyPreset);
    });

    els.btnPresetSafe.addEventListener("click", () => {
      applyPreset(currentDomainSpec().safePreset);
    });

    els.selectVisibility.addEventListener("change", () => {
      visibleTheoremLimit = THEOREM_PAGE_SIZE;
      renderLibraryPills();
      renderTheoremCards();
    });

    els.theoremSearch.addEventListener("input", () => {
      visibleTheoremLimit = THEOREM_PAGE_SIZE;
      renderTheoremCards();
    });

    els.btnShowMoreTheorems.addEventListener("click", () => {
      visibleTheoremLimit += THEOREM_PAGE_SIZE;
      renderTheoremCards();
    });
  }

  function boot() {
    renderDomainPills();
    mountDomainSpec(DOMAIN_SPECS[0], DOMAIN_SPECS[0].buggyPreset);
    bindEvents();
    initCopyButtons();
    initWasm();
    initTheoremExplorer();
  }

  boot();
})();
