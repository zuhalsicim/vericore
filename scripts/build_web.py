#!/usr/bin/env python3
# Copyright 2026 Zuhal Karadavut
# SPDX-License-Identifier: Apache-2.0

"""Static zero-dependency build pipeline for the VeriCore WebAssembly interactive page.

Steps:
1. Compile `vericore-wasm` for `wasm32-unknown-unknown --release` and normalize
   its WebAssembly export table into `web/dist/vericore_wasm.wasm`.
2. Generate and validate `web/dist/vericore-certificate.sarif` via `vericore-cli`.
3. Extract all 933 Lean 4.36.0 theorems (861 exported public + 72 private helpers)
   across the 13 constructive proof libraries into `web/dist/theorems.json`.
4. Copy `web/index.html`, `web/styles.css`, `web/app.js`, `web/css/*.css`, `web/js/*.js`,
   PWA icons, and `.nojekyll` into `web/dist/`.
"""

from __future__ import annotations

import json
import pathlib
import re
import subprocess
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
WEB_SRC_DIR = REPO_ROOT / "web"
WEB_DIST_DIR = WEB_SRC_DIR / "dist"

TARGET_WASM_EXPORTS = (
    "vericore_wasm_reset_input",
    "vericore_wasm_push_input_byte",
    "vericore_wasm_invoke",
    "vericore_wasm_read_output_byte",
    "vericore_ffi_reset_input",
    "vericore_ffi_push_input_byte",
    "vericore_ffi_invoke",
    "vericore_ffi_read_output_byte",
    "vericore_ffi_ct_is_all_zero_u64",
    "vericore_ffi_barrett_reduce",
    "vericore_ffi_mmio_contains_access",
    "vericore_ffi_sql_not_in_rewrite_sound",
    "vericore_ffi_whitney_no_jamming_i64",
)

CANONICAL_LIBRARIES = (
    "LibcruxVerify",
    "GpuSuballocVerify",
    "L4VirtioVerify",
    "ProbConsistencyGuard",
    "ClawVMVerify",
    "StenoAudit",
    "SqlRewriteGuard",
    "Finitum",
    "CircuitVerify",
    "DelegatedMcpIfc",
    "CompositionalGridSynth",
    "LyapunovLean4",
    "CadPegSafety",
)


def run_checked(cmd: list[str]) -> None:
    print(f"[build_web] running: {' '.join(cmd)}", flush=True)
    proc = subprocess.run(cmd, cwd=REPO_ROOT, check=False)
    if proc.returncode != 0:
        raise SystemExit(f"command failed with exit code {proc.returncode}: {' '.join(cmd)}")


def read_uleb128(buf: bytes, pos: int) -> tuple[int, int]:
    result = 0
    shift = 0
    while True:
        byte = buf[pos]
        pos += 1
        result |= (byte & 0x7F) << shift
        if (byte & 0x80) == 0:
            return result, pos
        shift += 7


def write_uleb128(val: int) -> bytes:
    out = bytearray()
    while True:
        byte = val & 0x7F
        val >>= 7
        if val != 0:
            byte |= 0x80
        out.append(byte)
        if val == 0:
            return bytes(out)


def normalize_wasm_exports(raw_wasm: bytes) -> bytes:
    """Strip debug/name custom sections and normalize Rust v0 mangled FFI exports."""
    if raw_wasm[:8] != b"\x00asm\x01\x00\x00\x00":
        raise ValueError("Invalid WebAssembly binary magic header")

    out = bytearray(raw_wasm[:8])
    pos = 8
    found_exports: set[str] = set()

    while pos < len(raw_wasm):
        sec_id = raw_wasm[pos]
        pos += 1
        sec_len, pos = read_uleb128(raw_wasm, pos)
        payload = raw_wasm[pos : pos + sec_len]
        pos += sec_len

        if sec_id == 0:
            continue

        if sec_id == 7:
            epos = 0
            count, epos = read_uleb128(payload, epos)
            kept: list[tuple[str, int, int]] = []
            seen_names: set[str] = set()

            for _ in range(count):
                nlen, epos = read_uleb128(payload, epos)
                name = payload[epos : epos + nlen].decode("utf-8", errors="replace")
                epos += nlen
                kind = payload[epos]
                epos += 1
                idx, epos = read_uleb128(payload, epos)

                if name == "memory" and "memory" not in seen_names:
                    kept.append(("memory", kind, idx))
                    seen_names.add("memory")
                    continue

                for target in TARGET_WASM_EXPORTS:
                    v0_suffix = f"{len(target)}{target}"
                    if (name == target or name.endswith(v0_suffix)) and target not in seen_names:
                        kept.append((target, kind, idx))
                        seen_names.add(target)
                        found_exports.add(target)
                        break

            new_payload = bytearray(write_uleb128(len(kept)))
            for export_name, kind, idx in kept:
                encoded = export_name.encode("utf-8")
                new_payload.extend(write_uleb128(len(encoded)))
                new_payload.extend(encoded)
                new_payload.append(kind)
                new_payload.extend(write_uleb128(idx))

            out.append(7)
            out.extend(write_uleb128(len(new_payload)))
            out.extend(new_payload)
        else:
            out.append(sec_id)
            out.extend(write_uleb128(len(payload)))
            out.extend(payload)

    missing = set(TARGET_WASM_EXPORTS) - found_exports
    if missing:
        raise RuntimeError(f"Missing expected WASM FFI exports: {sorted(missing)}")

    return bytes(out)


def strip_lean_comments_and_strings(src: str) -> str:
    """Replace comments and string contents with spaces while preserving line breaks."""
    chars: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0

    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                chars.extend((" ", " "))
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                chars.extend((" ", " "))
                i += 2
            else:
                chars.append("\n" if src[i] == "\n" else " ")
                i += 1
            continue

        if src[i : i + 2] == "/-":
            block_depth = 1
            chars.extend((" ", " "))
            i += 2
            continue

        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                chars.append(" ")
                i += 1
            continue

        if src[i] == '"':
            chars.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\":
                    chars.extend((" ", " "))
                    i += 2
                elif src[i] == '"':
                    chars.append(" ")
                    i += 1
                    break
                else:
                    chars.append("\n" if src[i] == "\n" else " ")
                    i += 1
            continue

        chars.append(src[i])
        i += 1

    return "".join(chars)


def infer_library_name(rel_posix: str) -> str:
    top = rel_posix.split("/", 1)[0]
    if top.endswith(".lean"):
        top = top[:-5]
    return top


def sanitize_preview(text: str) -> str:
    cleaned = text.replace("\u2014", "-").replace("\u2013", "-")
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    if len(cleaned) > 220:
        return cleaned[:217].rstrip() + "..."
    return cleaned


def extract_lean_theorems(lean_dir: pathlib.Path) -> list[dict[str, object]]:
    lean_files = sorted(
        p
        for p in lean_dir.rglob("*.lean")
        if ".lake" not in p.parts and "build" not in p.parts
    )
    records: list[dict[str, object]] = []
    decl_re = re.compile(r"^\s*(?:(private|protected)\s+)?theorem\s+([^\s({:\[]+)")
    ns_open_re = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.']+)")
    ns_end_re = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$")

    for path in lean_files:
        rel_posix = path.relative_to(lean_dir).as_posix()
        library = infer_library_name(rel_posix)
        raw_text = path.read_text(encoding="utf-8")
        stripped_text = strip_lean_comments_and_strings(raw_text)

        raw_lines = raw_text.splitlines()
        stripped_lines = stripped_text.splitlines()
        ns_stack: list[str] = []

        for idx, sline in enumerate(stripped_lines):
            m_ns = ns_open_re.match(sline)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue

            m_end = ns_end_re.match(sline)
            if m_end and ns_stack:
                ended = m_end.group(1)
                if ended and ns_stack[-1] == ended:
                    ns_stack.pop()
                elif ended is None:
                    ns_stack.pop()
                continue

            m_thm = decl_re.match(sline)
            if not m_thm:
                continue

            modifier = m_thm.group(1) or ""
            short_name = m_thm.group(2)
            visibility = "private" if modifier == "private" else "public"

            ns_prefix = ".".join(ns_stack)
            if ns_prefix and not short_name.startswith(ns_prefix + "."):
                qualified_name = f"{ns_prefix}.{short_name}"
            else:
                qualified_name = short_name

            sig_chunks: list[str] = []
            for look_ahead in range(idx, min(idx + 8, len(raw_lines))):
                chunk = raw_lines[look_ahead].split("--", 1)[0].strip()
                if not chunk:
                    continue
                if ":=" in chunk:
                    before_assign = chunk.split(":=", 1)[0].strip()
                    if before_assign:
                        sig_chunks.append(before_assign)
                    break
                sig_chunks.append(chunk)
                if chunk.endswith("by"):
                    break

            preview = sanitize_preview(" ".join(sig_chunks))
            records.append(
                {
                    "library": library,
                    "name": short_name,
                    "qualifiedName": qualified_name,
                    "visibility": visibility,
                    "file": rel_posix,
                    "line": idx + 1,
                    "signaturePreview": preview,
                }
            )

    return records


def write_lf_text(dest: pathlib.Path, content: str) -> None:
    normalized = content.replace("\r\n", "\n").replace("\r", "\n")
    if not normalized.endswith("\n") and normalized != "":
        normalized += "\n"
    dest.write_bytes(normalized.encode("utf-8"))


def check_public_page(html: str) -> None:
    """Keep the published URL and the visible author consistent with the metadata."""
    url = "https://zuhalsicimkaradavut.com/vericore/"
    required = (
        f'rel="canonical" href="{url}"',
        f'property="og:url" content="{url}"',
        'href="https://zuhalsicimkaradavut.com/cv/"',
    )
    if html.count("<h1>") != 1 or any(tag not in html for tag in required):
        raise SystemExit("Missing or inconsistent VeriCore landing page links")
    if "<noscript>" not in html or '<pre id="vstack-code" tabindex="0"' not in html:
        raise SystemExit("Missing fallback text or keyboard access to the code example")
    schema = re.search(r'<script type="application/ld\+json">(.*?)</script>', html, re.S)
    if not schema:
        raise SystemExit("Missing VeriCore page metadata")
    page = json.loads(schema.group(1))
    if page.get("url") != url or page.get("author", {}).get("name") != "Zuhal Karadavut":
        raise SystemExit("Unexpected VeriCore page URL or author")


def main() -> int:
    WEB_DIST_DIR.mkdir(parents=True, exist_ok=True)

    # 1. Build vericore-wasm for wasm32-unknown-unknown --release
    run_checked(
        [
            "cargo",
            "build",
            "-p",
            "vericore-wasm",
            "--target",
            "wasm32-unknown-unknown",
            "--release",
        ]
    )
    raw_wasm_path = (
        REPO_ROOT
        / "target"
        / "wasm32-unknown-unknown"
        / "release"
        / "vericore_wasm.wasm"
    )
    if not raw_wasm_path.is_file():
        raise SystemExit(f"Expected WASM binary missing at {raw_wasm_path}")

    clean_wasm = normalize_wasm_exports(raw_wasm_path.read_bytes())
    dist_wasm_path = WEB_DIST_DIR / "vericore_wasm.wasm"
    dist_wasm_path.write_bytes(clean_wasm)
    print(
        f"[build_web] wrote {dist_wasm_path.relative_to(REPO_ROOT)} ({len(clean_wasm) / 1024:.1f} KB)",
        flush=True,
    )

    # 2. Emit and validate SARIF 2.1.0 verification certificate
    dist_sarif_path = WEB_DIST_DIR / "vericore-certificate.sarif"
    run_checked(
        [
            "cargo",
            "run",
            "--release",
            "-p",
            "vericore-cli",
            "--",
            "certify",
            "--lean-dir",
            "lean",
            "--format",
            "sarif",
            "--output",
            str(dist_sarif_path),
        ]
    )
    sarif_text = dist_sarif_path.read_text(encoding="utf-8")
    write_lf_text(dist_sarif_path, sarif_text)
    sarif = json.loads(sarif_text)
    inv = sarif["runs"][0]["invocations"][0]
    props = inv["properties"]
    if not inv.get("executionSuccessful"):
        raise SystemExit("SARIF certificate reported executionSuccessful != true")
    if props.get("rustUnsafeTokenCount") != 0:
        raise SystemExit(f"Expected 0 unsafe tokens, got {props.get('rustUnsafeTokenCount')}")
    if props.get("leanSorryTokenCount") != 0:
        raise SystemExit(f"Expected 0 sorry tokens, got {props.get('leanSorryTokenCount')}")
    if props.get("leanExploitTokenCount") != 0:
        raise SystemExit(f"Expected 0 exploit tokens, got {props.get('leanExploitTokenCount')}")
    if props.get("leanAxiomTokenCount", 0) != 0:
        raise SystemExit(f"Expected 0 user axiom tokens, got {props.get('leanAxiomTokenCount')}")
    if props.get("domainsVerified") != 10:
        raise SystemExit(f"Expected 10 verified domains, got {props.get('domainsVerified')}")

    # 3. Parse Lean 4.36.0 theorems across all 13 proof libraries
    theorems = extract_lean_theorems(LEAN_DIR)
    public_count = sum(1 for t in theorems if t["visibility"] == "public")
    total_count = len(theorems)
    libraries_found = {str(t["library"]) for t in theorems}
    missing_libs = set(CANONICAL_LIBRARIES) - libraries_found
    if missing_libs:
        raise SystemExit(f"Missing Lean libraries in theorems.json: {sorted(missing_libs)}")
    if public_count != 861 or total_count != 933:
        raise SystemExit(
            f"Unexpected Lean theorem counts: public={public_count} (expected 861), total={total_count} (expected 933)"
        )

    dist_theorems_path = WEB_DIST_DIR / "theorems.json"
    theorems_json = json.dumps(theorems, indent=2, ensure_ascii=True)
    write_lf_text(dist_theorems_path, theorems_json)
    print(
        f"[build_web] wrote {dist_theorems_path.relative_to(REPO_ROOT)} ({public_count} exported / {total_count} total theorems)",
        flush=True,
    )

    # 4. Copy static frontend assets, modular ES/CSS subdirectories, PWA icons, manifest, and service worker
    static_assets = (
        "index.html",
        "styles.css",
        "app.js",
        "css/tokens.css",
        "css/layout.css",
        "css/components.css",
        "js/wasm_client.js",
        "js/catalog.js",
        "js/playground.js",
        "js/renderers.js",
        "js/cross_suite.js",
    )
    for asset_rel in static_assets:
        src_asset = WEB_SRC_DIR / asset_rel
        if not src_asset.is_file():
            raise SystemExit(f"Missing web asset: {src_asset}")
        content = src_asset.read_text(encoding="utf-8")
        if "\u2014" in content or "\u2013" in content:
            raise SystemExit(f"Forbidden em-dash or en-dash found in {src_asset}")
        if asset_rel == "index.html":
            check_public_page(content)
        dest_asset = WEB_DIST_DIR / asset_rel
        dest_asset.parent.mkdir(parents=True, exist_ok=True)
        write_lf_text(dest_asset, content)

    icons_dir = WEB_SRC_DIR / "icons"
    for icon_name in ("icon.svg", "icon-192.png", "icon-512.png", "apple-touch-icon.png"):
        src_icon = icons_dir / icon_name
        if not src_icon.is_file():
            raise SystemExit(f"Missing PWA icon asset: {src_icon}")
        if icon_name.endswith(".svg"):
            write_lf_text(WEB_DIST_DIR / icon_name, src_icon.read_text(encoding="utf-8"))
        else:
            (WEB_DIST_DIR / icon_name).write_bytes(src_icon.read_bytes())

    manifest_payload = {
        "name": "VeriCore: Lean 4 & Safe Rust Checks",
        "short_name": "VeriCore",
        "description": "Ten systems failure modes checked in your browser via safe Rust WebAssembly and 861 constructive Lean 4.36.0 theorems.",
        "start_url": "./",
        "scope": "./",
        "display": "standalone",
        "background_color": "#faf8f5",
        "theme_color": "#faf8f5",
        "icons": [
            {"src": "./icon.svg", "sizes": "any", "type": "image/svg+xml", "purpose": "any"},
            {"src": "./icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any"},
            {"src": "./icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any"},
        ],
    }
    write_lf_text(WEB_DIST_DIR / "manifest.webmanifest", json.dumps(manifest_payload, indent=2))

    precache_urls = [
        "./",
        "./index.html",
        "./styles.css",
        "./css/tokens.css",
        "./css/layout.css",
        "./css/components.css",
        "./app.js",
        "./js/wasm_client.js",
        "./js/catalog.js",
        "./js/playground.js",
        "./js/renderers.js",
        "./js/cross_suite.js",
        "./vericore_wasm.wasm",
        "./theorems.json",
        "./vericore-certificate.sarif",
        "./manifest.webmanifest",
        "./icon.svg",
        "./icon-192.png",
        "./icon-512.png",
        "./apple-touch-icon.png",
    ]
    sw_source = "\n".join(
        [
            "// Copyright 2026 Zuhal Karadavut",
            "// SPDX-License-Identifier: Apache-2.0",
            "",
            'const CACHE_NAME = "vericore-v1.2.0";',
            f"const PRECACHE_URLS = {json.dumps(precache_urls, indent=2)};",
            "",
            'self.addEventListener("install", (event) => {',
            "  event.waitUntil(",
            "    caches",
            "      .open(CACHE_NAME)",
            "      .then((cache) => cache.addAll(PRECACHE_URLS))",
            "      .then(() => self.skipWaiting()),",
            "  );",
            "});",
            "",
            'self.addEventListener("activate", (event) => {',
            "  event.waitUntil(",
            "    caches",
            "      .keys()",
            "      .then((keys) =>",
            "        Promise.all(",
            '          keys.filter((k) => k.startsWith("vericore-") && k !== CACHE_NAME).map((k) => caches.delete(k)),',
            "        ),",
            "      )",
            "      .then(() => self.clients.claim()),",
            "  );",
            "});",
            "",
            'function offlineResponse() {',
            '  return new Response("Offline", {',
            "    status: 503,",
            '    statusText: "Offline",',
            '    headers: { "Content-Type": "text/plain; charset=utf-8" },',
            "  });",
            "}",
            "",
            'self.addEventListener("fetch", (event) => {',
            "  const req = event.request;",
            '  if (req.method !== "GET") {',
            "    return;",
            "  }",
            "  const url = new URL(req.url);",
            "  if (url.origin !== self.location.origin) {",
            "    return;",
            "  }",
            '  if (req.mode === "navigate") {',
            "    event.respondWith(",
            "      fetch(req)",
            "        .then((res) => {",
            "          if (res.ok) {",
            "            const copy = res.clone();",
            '            void caches.open(CACHE_NAME).then((cache) => cache.put("./index.html", copy));',
            "          }",
            "          return res;",
            "        })",
            "        .catch(() =>",
            '          caches.match("./index.html", { ignoreSearch: true }).then(',
            '            (hit) => hit || caches.match("./", { ignoreSearch: true }),',
            "          ).then((hit) => hit || offlineResponse()),",
            "        ),",
            "    );",
            "    return;",
            "  }",
            "  event.respondWith(",
            "    caches.match(req, { ignoreSearch: true }).then((cached) => {",
            "      const network = fetch(req)",
            "        .then((res) => {",
            "          if (res.ok) {",
            "            const copy = res.clone();",
            "            void caches.open(CACHE_NAME).then((cache) => cache.put(req, copy));",
            "          }",
            "          return res;",
            "        })",
            "        .catch(() => cached || offlineResponse());",
            "      return cached || network;",
            "    }),",
            "  );",
            "});",
        ]
    )
    write_lf_text(WEB_DIST_DIR / "sw.js", sw_source)

    (WEB_DIST_DIR / ".nojekyll").write_bytes(b"")
    print("[build_web] VeriCore WebAssembly PWA page build complete.", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
