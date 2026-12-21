#!/usr/bin/env python3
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


def main() -> int:
    # Pass 1: build default ["cdylib", "rlib"] with v0 mangling + lto=off to inspect exact mangled names
    base_rustc_flags = ["-C", "symbol-mangling-version=v0", "-C", "lto=off"]
    run_checked(["cargo", "rustc", "--release", "-p", "vericore-wasm", "--lib", "--", *base_rustc_flags])

    release_dir = REPO_ROOT / "target" / "release"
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
    elif sys.platform == "darwin":
        for c_name, mangled in sym_map.items():
            link_args.extend(
                [
                    "-C",
                    f"link-arg=-Wl,-alias,_{mangled},_{c_name}",
                    "-C",
                    f"link-arg=-Wl,-exported_symbol,_{c_name}",
                ]
            )
    else:
        dyn_path = REPO_ROOT / "target" / "vericore_ffi.dyn"
        dyn_lines = ["{"] + [f"  {c_name};" for c_name in sym_map] + ["};"]
        dyn_path.write_bytes(("\n".join(dyn_lines) + "\n").encode("utf-8"))
        for c_name, mangled in sym_map.items():
            link_args.extend(["-C", f"link-arg=-Wl,--defsym,{c_name}={mangled}"])
        link_args.extend(["-C", f"link-arg=-Wl,--dynamic-list={dyn_path}"])

    cdylib_path = release_dir / shared_lib_filename()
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
