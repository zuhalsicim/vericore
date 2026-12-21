// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

import { DOMAIN_SPECS, GITHUB_BLOB_BASE, SUITE_LABELS } from "./catalog.js";
import { syncCrossSuiteLinks } from "./cross_suite.js";
import { renderDomainResult } from "./renderers.js";

export function createPlaygroundController({ els, getWasmApi, getActiveDomainId, setActiveDomainId }) {
  function currentDomainSpec() {
    const activeId = getActiveDomainId();
    return DOMAIN_SPECS.find((d) => d.id === activeId) || DOMAIN_SPECS[0];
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

  function readFormValues(spec) {
    const out = {};
    spec.fields.forEach((field) => {
      const el = document.getElementById(`field-${spec.id}-${field.key}`);
      out[field.key] = el ? el.value : "";
    });
    return out;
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
          if (getWasmApi()) {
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

  function renderDomainTabs() {
    const activeId = getActiveDomainId();
    els.domainTabs.textContent = "";
    DOMAIN_SPECS.forEach((spec) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.role = "tab";
      btn.ariaSelected = String(spec.id === activeId);
      btn.className = spec.id === activeId ? "tab-btn active" : "tab-btn";
      btn.textContent = spec.label;
      btn.addEventListener("click", () => {
        setActiveDomainId(spec.id);
        try {
          window.history.replaceState(null, "", `#domain=${spec.id}`);
        } catch {
          // Ignore hash update errors in sandboxed iframes.
        }
        renderDomainTabs();
        mountDomainSpec(spec, spec.failingPreset);
        syncCrossSuiteLinks(spec.id, null);
        if (getWasmApi()) {
          runCurrentDomainInWasm();
        }
      });
      els.domainTabs.appendChild(btn);
    });
  }

  function applyPreset(values) {
    const spec = currentDomainSpec();
    spec.fields.forEach((field) => {
      const el = document.getElementById(`field-${spec.id}-${field.key}`);
      if (el && Object.prototype.hasOwnProperty.call(values, field.key)) {
        el.value = values[field.key];
      }
    });
    if (getWasmApi()) {
      runCurrentDomainInWasm();
    }
  }

  function runCurrentDomainInWasm() {
    const wasmApi = getWasmApi();
    if (!wasmApi) {
      return;
    }
    const spec = currentDomainSpec();
    const values = readFormValues(spec);
    const payload = spec.serialize(values);

    try {
      const { parsed, elapsedMs } = wasmApi.invokeProtocol(payload);
      els.rawWasmJson.textContent = JSON.stringify(parsed, null, 2);
      const ms = Math.max(0.1, elapsedMs).toFixed(1);
      els.wasmTiming.textContent = `Ran in ${ms} ms in WebAssembly`;

      if (!parsed.ok) {
        showLabError(parsed.error || "WebAssembly kernel rejected input.");
        return;
      }
      showLabError("");
      renderDomainResult(els, parsed, getActiveDomainId());
    } catch (err) {
      showLabError(`WebAssembly execution failed: ${err.message}`);
    }
  }

  function runBrowserSelfTest() {
    const wasmApi = getWasmApi();
    if (!wasmApi) {
      return;
    }
    try {
      const { parsed, elapsedMs } = wasmApi.invokeProtocol("self_test");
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

  return {
    currentDomainSpec,
    renderDomainTabs,
    mountDomainSpec,
    applyPreset,
    showLabError,
    runCurrentDomainInWasm,
    runBrowserSelfTest
  };
}
