# Contributing to VeriCore

Contributions that tighten formal proofs, add differential edge-case tests, improve documentation clarity, or extend existing verification kernels are welcome.

## Design Invariants

Every pull request must preserve six repository-wide invariants:

1. **Zero external Rust dependencies:** `Cargo.lock` must contain only internal workspace crates. Do not add third-party crates from `crates.io` or git repositories (`cargo deny check` enforces this in CI).
2. **Zero `unsafe` Rust:** Every crate root and integration test must begin with `#![forbid(unsafe_code)]`, and `vericore certify` (`VC001`) must report `0` `unsafe` tokens across `crates/`.
3. **Constructive Lean 4.36.0 proofs:** All Lean theorems under `lean/` must compile without `sorry` (`VC002`), without kernel-bypass attributes or `Classical.choice` / `native_decide` (`VC003`), and without user-declared `axiom` items (`VC004`). Every new public theorem must be checked in `lean/Vericore/AxiomCheck.lean`.
4. **Focused module sizes:** Keep individual `.rs`, `.js`, and `.css` source files focused and under 500 lines. Split growing modules by responsibility rather than accumulating multi-thousand-line files.
5. **Apache-2.0 SPDX headers and LF line endings:** Every `.rs`, `.h`, `.c`, `.cpp`, `.js`, `.lean`, `.py`, and `.css` source file must carry the 2-line `Apache-2.0` SPDX header and use pure LF (`\n`) line endings (`python3 scripts/check_spdx.py`).
6. **Frozen C11/C++20 and WASM ABI:** Do not remove or rename any of the 13 `vericore_ffi_*` / `vericore_wasm_*` symbols in `include/vericore.h`, CLI `vericore invoke` subcommands, or `#domain=<slug>` deep-links without a major version bump.

## Prerequisites

- **Rust:** Stable toolchain (`rustfmt`, `clippy`, and target `wasm32-unknown-unknown`).
- **Lean 4:** Toolchain pinned in `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`) via [`elan`](https://github.com/leanprover/elan).
- **Python:** Python 3.10 or newer (standard library only for build and test scripts).
- **C11 / C++20 and Node.js (for FFI and WASM checks):** `cc` / `c++` (`gcc` or `clang`) and `node` 20+.

## Local Verification Suite

Run the full check suite from the repository root before opening a pull request:

```bash
# 1. SPDX headers and LF line endings
python3 scripts/check_spdx.py

# 2. Constructive Lean 4.36.0 proofs and axiom gate
cd lean
lake build
lake env lean Vericore/AxiomCheck.lean
cd ..

# 3. Rust formatting, Clippy, unit/integration tests, and SARIF 2.1.0 audit
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
cargo run -p vericore-cli -- certify --lean-dir lean --crates-dir crates

# 4. Native shared library, examples (Rust, Python ctypes, C11, C++20), and benchmarks
python3 scripts/build_cdylib.py
python3 scripts/test_examples.py

# 5. WebAssembly browser studio build
python3 scripts/build_web.py
```

## License

By contributing to VeriCore, you agree that your contributions will be licensed under the Apache License, Version 2.0 (`LICENSE` and `NOTICE`).
