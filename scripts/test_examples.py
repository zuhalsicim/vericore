#!/usr/bin/env python3
# Copyright 2026 Zuhal Karadavut
# SPDX-License-Identifier: Apache-2.0

"""Build and execute all Rust, Python ctypes, C11, C++20, and benchmark examples."""

from __future__ import annotations

import argparse
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


def run_checked(cmd: list[str], env: dict[str, str] | None = None) -> None:
    print(f"[test_examples] running: {' '.join(cmd)}", flush=True)
    proc = subprocess.run(cmd, cwd=REPO_ROOT, env=env, check=False)
    if proc.returncode != 0:
        raise SystemExit(f"command failed ({proc.returncode}): {' '.join(cmd)}")


def shared_lib_path() -> pathlib.Path:
    rel_dir = REPO_ROOT / "target" / "release"
    if sys.platform == "win32":
        return rel_dir / "vericore_wasm.dll"
    if sys.platform == "darwin":
        return rel_dir / "libvericore_wasm.dylib"
    return rel_dir / "libvericore_wasm.so"


def find_compiler(candidates: tuple[str, ...]) -> str | None:
    for name in candidates:
        resolved = shutil.which(name)
        if resolved:
            return resolved
    return None


def compile_and_run_unix_ffi(
    compiler: str,
    std_flag: str,
    source_rel: str,
    bin_name: str,
    release_dir: pathlib.Path,
) -> None:
    with tempfile.TemporaryDirectory(prefix="vericore_ffi_example_") as tmp:
        out_bin = pathlib.Path(tmp) / bin_name
        cmd = [
            compiler,
            std_flag,
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            f"-I{REPO_ROOT / 'include'}",
            str(REPO_ROOT / source_rel),
            f"-L{release_dir}",
            "-lvericore_wasm",
            f"-Wl,-rpath,{release_dir}",
            "-o",
            str(out_bin),
        ]
        run_checked(cmd)
        env = dict(os.environ)
        ld_key = "DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH"
        existing = env.get(ld_key, "")
        env[ld_key] = f"{release_dir}:{existing}" if existing else str(release_dir)
        run_checked([str(out_bin)], env=env)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--require-c-compilers",
        action="store_true",
        help="Fail if C11 or C++20 compilers are unavailable on this host.",
    )
    args = parser.parse_args()

    # 1. Rust umbrella crate examples
    for example_name in ("quickstart", "quickstart_all_domains", "lyapunov_and_whitney_cps"):
        run_checked(["cargo", "run", "-p", "vericore", "--example", example_name])

    # 2. Zero-dependency kernel benchmark smoke run
    run_checked(
        ["cargo", "run", "--release", "-p", "vericore", "--example", "bench_kernels", "--", "--smoke"]
    )

    # 3. Native C11/C++20 shared library + Python ctypes bridge
    cdylib = shared_lib_path()
    if not cdylib.is_file():
        run_checked([sys.executable, "scripts/build_cdylib.py"])
    run_checked([sys.executable, "examples/python_ctypes_bridge.py"])

    # 4. C11 and C++20 header/FFI examples against include/vericore.h
    release_dir = (REPO_ROOT / "target" / "release").resolve()
    if sys.platform != "win32":
        c_compiler = find_compiler(("cc", "gcc", "clang"))
        cxx_compiler = find_compiler(("c++", "g++", "clang++"))
        if not c_compiler or not cxx_compiler:
            if args.require_c_compilers:
                raise SystemExit(
                    "[test_examples] ERROR: --require-c-compilers set, but C11/C++20 compiler missing."
                )
            print("[test_examples] C11/C++20 compilers not found; skipping native C/C++ examples.")
        else:
            compile_and_run_unix_ffi(
                c_compiler, "-std=c11", "examples/c11_ffi_smoke.c", "c11_ffi_smoke", release_dir
            )
            compile_and_run_unix_ffi(
                cxx_compiler, "-std=c++20", "examples/cpp20_invoke.cpp", "cpp20_invoke", release_dir
            )
    else:
        if args.require_c_compilers:
            raise SystemExit(
                "[test_examples] ERROR: --require-c-compilers is supported on Unix runners (Linux/macOS)."
            )
        print(
            "[test_examples] Windows host verified via ctypes against vericore_wasm.dll; "
            "C11/C++20 gcc/clang link check runs on Linux/macOS CI."
        )

    print("[test_examples] PASS: all examples and benchmark smoke runs succeeded.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
