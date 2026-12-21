// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

export const PHYSDECK_BASE_URL = "https://zuhalsicimkaradavut.com/physdeck/";
export const INVARIA_BASE_URL = "https://zuhalsicimkaradavut.com/invaria/";

export const DOMAIN_TO_INVARIA_GATE = {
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

export function encodeBase64UrlUtf8(rawText) {
  const bytes = new TextEncoder().encode(rawText);
  let binary = "";
  for (let i = 0; i < bytes.length; i += 1) {
    binary += String.fromCharCode(bytes[i]);
  }
  return btoa(binary).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/g, "");
}

export function buildPhysDeckPermalinkFromWasm(data) {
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
    version: "1.2.0",
    title: `VeriCore (${cmd}): ${verdict}`,
    gateName: `vericore.${cmd}`,
    verdict,
    summary: String(summary),
    frames
  };
  return `${PHYSDECK_BASE_URL}#trace=${encodeBase64UrlUtf8(JSON.stringify(trace))}`;
}

export function syncCrossSuiteLinks(domainId, wasmData) {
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
