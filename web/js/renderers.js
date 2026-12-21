// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

import { syncCrossSuiteLinks } from "./cross_suite.js";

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

export function renderTraceSection(els, data) {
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

export function renderDomainResult(els, data, fallbackDomainId) {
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

  renderTraceSection(els, data);
  syncCrossSuiteLinks(data.command || fallbackDomainId, data);
}
