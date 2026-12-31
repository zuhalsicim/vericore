// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

import {
  DOMAIN_SPECS,
  GITHUB_BLOB_BASE,
  LIBRARY_FILTERS,
  STACK_SNIPPETS,
  THEOREM_PAGE_SIZE,
  resolveDomainFromHash
} from "./js/catalog.js";
import { syncCrossSuiteLinks } from "./js/cross_suite.js";
import { createPlaygroundController } from "./js/playground.js";
import { loadWasmKernel } from "./js/wasm_client.js";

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

const playground = createPlaygroundController({
  els,
  getWasmApi: () => wasmApi,
  getActiveDomainId: () => activeDomainId,
  setActiveDomainId: (nextId) => {
    activeDomainId = nextId;
  }
});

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

async function initWasm() {
  try {
    wasmApi = await loadWasmKernel("./vericore_wasm.wasm");
    els.btnRunWasm.disabled = false;
    els.btnRunSuite.disabled = false;
    els.suiteStatus.textContent = `WebAssembly module ready (${wasmApi.sizeKb} KB, 0 unsafe blocks)`;
    playground.runCurrentDomainInWasm();
  } catch (err) {
    els.wasmTiming.textContent = "WebAssembly load failed";
    els.suiteStatus.textContent = "WebAssembly load failed";
    playground.showLabError(`Could not load vericore_wasm.wasm: ${err.message}`);
  }
}

function scopedTheorems() {
  if (els.selectVisibility.value === "public") {
    return allTheorems.filter((t) => t.visibility === "public");
  }
  return allTheorems;
}

function filteredTheorems() {
  const base = scopedTheorems();
  const byLib = activeLibrary === "All" ? base : base.filter((t) => t.library === activeLibrary);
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
    tdLib.textContent = thm.visibility === "private" ? `${thm.library} (private)` : thm.library;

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
    playground.runCurrentDomainInWasm();
  });

  els.btnPresetFailing.addEventListener("click", () => {
    playground.applyPreset(playground.currentDomainSpec().failingPreset);
  });

  els.btnPresetValid.addEventListener("click", () => {
    playground.applyPreset(playground.currentDomainSpec().validPreset);
  });

  els.btnRunSuite.addEventListener("click", playground.runBrowserSelfTest);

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
  tabs.forEach((btn) => {
    btn.addEventListener("click", () => {
      const key = btn.getAttribute("data-vstack") || "rust";
      if (STACK_SNIPPETS[key]) {
        codeEl.textContent = STACK_SNIPPETS[key];
        tabs.forEach((b) => {
          b.classList.toggle("active", b === btn);
          b.setAttribute("aria-pressed", String(b === btn));
        });
      }
    });
  });
  if (copyBtn && navigator.clipboard && typeof navigator.clipboard.writeText === "function") {
    copyBtn.addEventListener("click", () => {
      navigator.clipboard
        .writeText(codeEl.textContent || "")
        .then(() => {
          const orig = copyBtn.textContent;
          copyBtn.textContent = "Copied";
          setTimeout(() => {
            copyBtn.textContent = orig;
          }, 1800);
        })
        .catch(() => {});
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
  playground.renderDomainTabs();
  playground.mountDomainSpec(initialSpec, initialSpec.failingPreset);
  syncCrossSuiteLinks(initialSpec.id, null);
  bindEvents();
  window.addEventListener("hashchange", () => {
    const nextSpec = resolveDomainFromHash();
    if (nextSpec && nextSpec.id !== activeDomainId) {
      activeDomainId = nextSpec.id;
      playground.renderDomainTabs();
      playground.mountDomainSpec(nextSpec, nextSpec.failingPreset);
      syncCrossSuiteLinks(nextSpec.id, null);
      if (wasmApi) {
        playground.runCurrentDomainInWasm();
      }
    }
  });
  initWasm();
  initTheoremBrowser();
}

boot();
