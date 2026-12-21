#!/usr/bin/env python3
# Copyright 2026 Zuhal Karadavut
# SPDX-License-Identifier: Apache-2.0

"""Zero-dependency Python ctypes bridge for the compiled `vericore_wasm` shared library.

Certifies an exact rational 3x3 Sum-of-Squares `L D L^T` Gram matrix, refutes an
IEEE-754 `-1e-6` false-PSD candidate, and verifies Vulkan `bufferImageGranularity`
page separation across linear and optimal GPU sub-allocations.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


def default_cdylib_path() -> pathlib.Path:
    if sys.platform == "win32":
        name = "vericore_wasm.dll"
    elif sys.platform == "darwin":
        name = "libvericore_wasm.dylib"
    else:
        name = "libvericore_wasm.so"
    return REPO_ROOT / "target" / "release" / name


class VeriCoreBridge:
    def __init__(self, lib_path: pathlib.Path) -> None:
        if not lib_path.is_file():
            raise FileNotFoundError(
                f"Shared library not found at {lib_path}; run `python scripts/build_cdylib.py` first."
            )
        self._lib = ctypes.CDLL(str(lib_path))

        self._lib.vericore_ffi_reset_input.argtypes = []
        self._lib.vericore_ffi_reset_input.restype = None

        self._lib.vericore_ffi_push_input_byte.argtypes = [ctypes.c_uint8]
        self._lib.vericore_ffi_push_input_byte.restype = None

        self._lib.vericore_ffi_invoke.argtypes = []
        self._lib.vericore_ffi_invoke.restype = ctypes.c_uint32

        self._lib.vericore_ffi_read_output_byte.argtypes = [ctypes.c_uint32]
        self._lib.vericore_ffi_read_output_byte.restype = ctypes.c_uint8

        self._lib.vericore_ffi_barrett_reduce.argtypes = [ctypes.c_int16]
        self._lib.vericore_ffi_barrett_reduce.restype = ctypes.c_int16

        self._lib.vericore_ffi_mmio_contains_access.argtypes = [
            ctypes.c_uint64,
            ctypes.c_uint64,
            ctypes.c_uint8,
            ctypes.c_uint64,
            ctypes.c_uint32,
            ctypes.c_uint8,
        ]
        self._lib.vericore_ffi_mmio_contains_access.restype = ctypes.c_uint8

    def barrett_reduce(self, x: int) -> int:
        return int(self._lib.vericore_ffi_barrett_reduce(x))

    def mmio_contains_access(
        self,
        base_offset: int,
        size: int,
        writable: bool,
        offset: int,
        access_len: int,
        is_write: bool,
    ) -> bool:
        res = self._lib.vericore_ffi_mmio_contains_access(
            base_offset,
            size,
            int(writable),
            offset,
            access_len,
            int(is_write),
        )
        return bool(res)

    def invoke(self, command_payload: str) -> dict[str, object]:
        self._lib.vericore_ffi_reset_input()
        for byte in command_payload.encode("utf-8"):
            self._lib.vericore_ffi_push_input_byte(byte)
        out_len = int(self._lib.vericore_ffi_invoke())
        raw = bytes(self._lib.vericore_ffi_read_output_byte(i) for i in range(out_len))
        return json.loads(raw.decode("utf-8"))


def main() -> int:
    parser = argparse.ArgumentParser(description="Run VeriCore ctypes FFI verification checks.")
    parser.add_argument(
        "--lib",
        type=pathlib.Path,
        default=default_cdylib_path(),
        help="Path to compiled vericore_wasm shared library.",
    )
    args = parser.parse_args()

    bridge = VeriCoreBridge(args.lib)

    assert bridge.barrett_reduce(32000) == -1290
    assert not bridge.mmio_contains_access(0x1000, 256, False, (1 << 64) - 4, 8, False)

    certified = bridge.invoke("ldlt\n1\n4, 2, -2; 2, 5, 1; -2, 1, 6")
    assert certified["ok"] is True and certified["isStrictPd"] is True

    refuted = bridge.invoke("ldlt\n0\n1, 1; 1, 999999/1000000")
    assert refuted["ok"] is True and refuted["isPsd"] is False

    gpu = bridge.invoke("gpu_alloc\n4096\n1\nlinear:2048,optimal:2048,linear:4096,optimal:8192")
    assert gpu["ok"] is True
    naive_info = gpu["naive"]
    verified_info = gpu["verified"]
    assert isinstance(naive_info, dict) and naive_info["pageConflicts"] == 1
    assert isinstance(verified_info, dict) and verified_info["pageConflicts"] == 0
    assert verified_info["coalescedFreeBlocks"] == 1

    print(
        f"[python_ctypes_bridge] PASS on {args.lib.name}: "
        f"3x3 LDLT dDiag={certified['dDiag']}, false-PSD witness={refuted['violationWitness']}, "
        f"Vulkan 4096 B page conflicts {naive_info['pageConflicts']} -> {verified_info['pageConflicts']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
