#!/usr/bin/env python3
# Copyright 2026 Zuhal Karadavut
# SPDX-License-Identifier: Apache-2.0

"""Zero-unsafe native C11/C++20 shared library builder for `vericore-wasm`.

Preserves `#![forbid(unsafe_code)]` across all 13 Rust crates (`0` `unsafe` tokens).
Because `crates/vericore-wasm/Cargo.toml` declares `crate-type = ["cdylib", "rlib"]`,
compiling without overriding `--crate-type` keeps all `pub extern "C" fn` symbols
globally visible in the shared object files with a deterministic v0 mangled name,
allowing the platform linker (`/DEF:` on Windows, `--defsym` on Linux, `-alias` on macOS)
to export the exact C11/C++20 symbol names from `include/vericore.h`.
"""

from __future__ import annotations

import ctypes
import json
import os
import pathlib
import re
import subprocess
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

TARGET_C_EXPORTS = (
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


def run_checked(cmd: list[str]) -> None:
    print(f"[build_cdylib] running: {' '.join(cmd)}", flush=True)
    proc = subprocess.run(cmd, cwd=REPO_ROOT, check=False)
    if proc.returncode != 0:
        raise SystemExit(f"command failed ({proc.returncode}): {' '.join(cmd)}")


def discover_v0_mangled_symbols(rlib_path: pathlib.Path) -> dict[str, str]:
    raw = rlib_path.read_bytes()
    mapping: dict[str, str] = {}
    for target in TARGET_C_EXPORTS:
        suffix = f"{len(target)}{target}".encode("ascii")
        pattern = re.compile(rb"(_RNv[A-Za-z0-9_]*" + re.escape(suffix) + rb")(?![A-Za-z0-9_])")
        matches = sorted({m.group(1).decode("ascii") for m in pattern.finditer(raw)})
        if not matches:
            raise RuntimeError(f"Could not locate Rust v0 symbol for {target} in {rlib_path}")
        mapping[target] = matches[0]
    return mapping


def shared_lib_filename() -> str:
    if sys.platform == "win32":
        return "vericore_wasm.dll"
    if sys.platform == "darwin":
        return "libvericore_wasm.dylib"
    return "libvericore_wasm.so"


def verify_ctypes_cdylib(cdylib_path: pathlib.Path) -> None:
    lib = ctypes.CDLL(str(cdylib_path))
    reset_fn = lib.vericore_ffi_reset_input
    reset_fn.argtypes = []
    reset_fn.restype = None

    push_fn = lib.vericore_ffi_push_input_byte
    push_fn.argtypes = [ctypes.c_uint8]
    push_fn.restype = None

    invoke_fn = lib.vericore_ffi_invoke
    invoke_fn.argtypes = []
    invoke_fn.restype = ctypes.c_uint32

    read_fn = lib.vericore_ffi_read_output_byte
    read_fn.argtypes = [ctypes.c_uint32]
    read_fn.restype = ctypes.c_uint8

    barrett_fn = lib.vericore_ffi_barrett_reduce
    barrett_fn.argtypes = [ctypes.c_int16]
    barrett_fn.restype = ctypes.c_int16
    if barrett_fn(32000) != -1290:
        raise RuntimeError(f"Unexpected barrett_reduce(32000) = {barrett_fn(32000)}")

    reset_fn()
    for b in b"ldlt\n0\n1, 1; 1, 999999/1000000":
        push_fn(b)
    out_len = invoke_fn()
    raw_json = bytes(read_fn(i) for i in range(out_len)).decode("utf-8")
    parsed = json.loads(raw_json)
    if not parsed.get("ok") or parsed.get("isPsd") is not False:
        raise RuntimeError(f"Unexpected FFI ldlt payload: {raw_json}")
    print(f"[build_cdylib] Verified ctypes C11/C++20 FFI on {cdylib_path.name}: {raw_json}", flush=True)


def build_linux_shim_c(sym_map: dict[str, str]) -> str:
    m = sym_map
    return f"""#include <stdint.h>

extern void {m["vericore_wasm_reset_input"]}(void);
extern void {m["vericore_wasm_push_input_byte"]}(uint8_t byte);
extern uint32_t {m["vericore_wasm_invoke"]}(void);
extern uint8_t {m["vericore_wasm_read_output_byte"]}(uint32_t idx);
extern void {m["vericore_ffi_reset_input"]}(void);
extern void {m["vericore_ffi_push_input_byte"]}(uint8_t byte);
extern uint32_t {m["vericore_ffi_invoke"]}(void);
extern uint8_t {m["vericore_ffi_read_output_byte"]}(uint32_t idx);
extern uint8_t {m["vericore_ffi_ct_is_all_zero_u64"]}(uint64_t val);
extern int16_t {m["vericore_ffi_barrett_reduce"]}(int16_t x);
extern uint8_t {m["vericore_ffi_mmio_contains_access"]}(uint64_t base_offset, uint64_t size, uint8_t writable, uint64_t offset, uint32_t access_len, uint8_t is_write);
extern uint8_t {m["vericore_ffi_sql_not_in_rewrite_sound"]}(uint8_t subquery_not_null, uint8_t same_int_affinity);
extern int32_t {m["vericore_ffi_whitney_no_jamming_i64"]}(int64_t mu_num, int64_t mu_den, int64_t f1, int64_t f2, int64_t m_over_r_num, int64_t m_over_r_den, int64_t fz_num, int64_t fz_den);

#define VC_EXPORT __attribute__((visibility("default")))

VC_EXPORT void vericore_wasm_reset_input(void) {{ {m["vericore_wasm_reset_input"]}(); }}
VC_EXPORT void vericore_wasm_push_input_byte(uint8_t byte) {{ {m["vericore_wasm_push_input_byte"]}(byte); }}
VC_EXPORT uint32_t vericore_wasm_invoke(void) {{ return {m["vericore_wasm_invoke"]}(); }}
VC_EXPORT uint8_t vericore_wasm_read_output_byte(uint32_t idx) {{ return {m["vericore_wasm_read_output_byte"]}(idx); }}
VC_EXPORT void vericore_ffi_reset_input(void) {{ {m["vericore_ffi_reset_input"]}(); }}
VC_EXPORT void vericore_ffi_push_input_byte(uint8_t byte) {{ {m["vericore_ffi_push_input_byte"]}(byte); }}
VC_EXPORT uint32_t vericore_ffi_invoke(void) {{ return {m["vericore_ffi_invoke"]}(); }}
VC_EXPORT uint8_t vericore_ffi_read_output_byte(uint32_t idx) {{ return {m["vericore_ffi_read_output_byte"]}(idx); }}
VC_EXPORT uint8_t vericore_ffi_ct_is_all_zero_u64(uint64_t val) {{ return {m["vericore_ffi_ct_is_all_zero_u64"]}(val); }}
VC_EXPORT int16_t vericore_ffi_barrett_reduce(int16_t x) {{ return {m["vericore_ffi_barrett_reduce"]}(x); }}
VC_EXPORT uint8_t vericore_ffi_mmio_contains_access(uint64_t base_offset, uint64_t size, uint8_t writable, uint64_t offset, uint32_t access_len, uint8_t is_write) {{
    return {m["vericore_ffi_mmio_contains_access"]}(base_offset, size, writable, offset, access_len, is_write);
}}
VC_EXPORT uint8_t vericore_ffi_sql_not_in_rewrite_sound(uint8_t subquery_not_null, uint8_t same_int_affinity) {{
    return {m["vericore_ffi_sql_not_in_rewrite_sound"]}(subquery_not_null, same_int_affinity);
}}
VC_EXPORT int32_t vericore_ffi_whitney_no_jamming_i64(int64_t mu_num, int64_t mu_den, int64_t f1, int64_t f2, int64_t m_over_r_num, int64_t m_over_r_den, int64_t fz_num, int64_t fz_den) {{
    return {m["vericore_ffi_whitney_no_jamming_i64"]}(mu_num, mu_den, f1, f2, m_over_r_num, m_over_r_den, fz_num, fz_den);
}}
"""


def main() -> int:
    release_dir = REPO_ROOT / "target" / "release"
    cdylib_path = release_dir / shared_lib_filename()
    if cdylib_path.exists():
        cdylib_path.unlink()

    if sys.platform not in ("win32", "darwin"):
        # Disable workspace ThinLTO bitcode across all dependencies so GNU ld links pure native ELF objects
        linux_env = dict(os.environ)
        linux_env["CARGO_PROFILE_RELEASE_LTO"] = "false"
        linux_env["CARGO_PROFILE_RELEASE_EMBED_BITCODE"] = "false"
        proc = subprocess.run(
            [
                "cargo",
                "rustc",
                "--release",
                "-p",
                "vericore-wasm",
                "--crate-type",
                "staticlib",
                "--",
                "-C",
                "symbol-mangling-version=v0",
                "-C",
                "relocation-model=pic",
            ],
            cwd=REPO_ROOT,
            env=linux_env,
            check=False,
        )
        if proc.returncode != 0:
            raise SystemExit(f"Linux staticlib build failed ({proc.returncode})")
        static_path = release_dir / "libvericore_wasm.a"
        if not static_path.is_file():
            raise SystemExit(f"Expected Linux staticlib missing at {static_path}")
        sym_map = discover_v0_mangled_symbols(static_path)
        globalize_flags = [f"--globalize-symbol={mangled}" for mangled in set(sym_map.values())]
        run_checked(["objcopy", *globalize_flags, str(static_path)])
        run_checked(["ranlib", str(static_path)])

        shim_path = REPO_ROOT / "target" / "vericore_ffi_shim.c"
        shim_path.write_bytes(build_linux_shim_c(sym_map).encode("utf-8"))
        ver_path = REPO_ROOT / "target" / "vericore_ffi.map"
        ver_lines = ["{ global:"] + [f"  {c_name};" for c_name in sym_map] + ["local: *; };"]
        ver_path.write_bytes(("\n".join(ver_lines) + "\n").encode("utf-8"))
        run_checked(
            [
                "cc",
                "-shared",
                "-fPIC",
                "-O2",
                "-o",
                str(cdylib_path),
                str(shim_path),
                "-Wl,--start-group",
                str(static_path),
                "-Wl,--end-group",
                f"-Wl,--version-script={ver_path}",
                "-lpthread",
                "-ldl",
                "-lm",
            ]
        )
        if not cdylib_path.is_file():
            raise SystemExit(f"Expected shared library missing at {cdylib_path}")
        verify_ctypes_cdylib(cdylib_path)
        return 0

    # Pass 1 (Windows & macOS): build default ["cdylib", "rlib"] with v0 mangling + lto=off
    base_rustc_flags = ["-C", "symbol-mangling-version=v0", "-C", "lto=off"]
    run_checked(["cargo", "rustc", "--release", "-p", "vericore-wasm", "--lib", "--", *base_rustc_flags])

    rlib_path = release_dir / "libvericore_wasm.rlib"
    if not rlib_path.is_file():
        candidates = sorted(
            list(release_dir.glob("*vericore_wasm*.rlib"))
            + list((release_dir / "deps").glob("*vericore_wasm*.rlib")),
            key=lambda p: p.stat().st_mtime,
            reverse=True,
        )
        if not candidates:
            raise SystemExit(f"No *vericore_wasm*.rlib found under {release_dir}")
        rlib_path = candidates[0]

    sym_map = discover_v0_mangled_symbols(rlib_path)
    link_args = list(base_rustc_flags)

    if sys.platform == "win32":
        def_path = REPO_ROOT / "target" / "vericore_ffi.def"
        lines = ["LIBRARY vericore_wasm", "EXPORTS"]
        for c_name, mangled in sym_map.items():
            lines.append(f"  {c_name}={mangled}")
        def_path.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))
        link_args.extend(["-C", f"link-arg=/DEF:{def_path}"])
    else:
        for c_name, mangled in sym_map.items():
            link_args.extend(
                [
                    "-C",
                    f"link-arg=-Wl,-alias,_{mangled},_{c_name}",
                    "-C",
                    f"link-arg=-Wl,-exported_symbol,_{c_name}",
                ]
            )

    if cdylib_path.exists():
        cdylib_path.unlink()

    # Pass 2: link ["cdylib", "rlib"] with the exact same crate hash + export alias map
    run_checked(["cargo", "rustc", "--release", "-p", "vericore-wasm", "--lib", "--", *link_args])
    if not cdylib_path.is_file():
        raise SystemExit(f"Expected shared library missing at {cdylib_path}")

    verify_ctypes_cdylib(cdylib_path)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
