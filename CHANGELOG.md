# Changelog

All notable changes to VeriCore are documented in this file.

## [1.2.0] - 2026-12-21

### Added

- Modularized workspace integration tests across `crates/vericore/tests/` covering all 10 verification domains and the 5-stage cross-domain pipeline (`ifc -> sql -> cps -> virtio -> sha256`).
- Added runnable multi-language examples: `crates/vericore/examples/quickstart_all_domains.rs`, `crates/vericore/examples/lyapunov_and_whitney_cps.rs`, `examples/c11_ffi_smoke.c`, `examples/cpp20_invoke.cpp`, and `examples/python_ctypes_bridge.py`, validated in CI via `scripts/test_examples.py`.
- Added zero-dependency release throughput benchmark suite `benchmarks/bench_kernels.rs` measuring SWAR Rule 30 Gcells/s, ML-KEM Barrett reduction Mops/s, Vulkan `bufferImageGranularity` alloc/free ops/s, and exact rational `L D L^T` Gram decompositions/s.
- Added rule `VC004` (`LeanZeroUserAxioms`) to `vericore certify` to detect and reject user-declared `axiom` statements in `.lean` files alongside `VC001` (`unsafe`), `VC002` (`sorry`), and `VC003` (kernel-bypass attributes).
- Added repository governance and supply-chain verification: `Apache-2.0` `LICENSE` and `NOTICE`, enforced 2-line SPDX headers (`scripts/check_spdx.py`), `deny.toml` (`cargo-deny`), `.typos.toml` (`typos`), SHA-pinned GitHub Actions audited with `zizmor`, GitHub SLSA release build provenance attestations (`actions/attest-build-provenance`), `ARCHITECTURE.md`, `CONTRIBUTING.md`, `SECURITY.md`, `CITATION.cff`, `cliff.toml`, and `.github/pull_request_template.md`.

### Changed

- Refactored monolithic Rust and browser files (`vericore-wasm`, `vericore-cli`, `vericore-prob`, `vericore-ifc`, `vericore-cps`, `vericore-gpu-alloc`, `vericore-virtio`, `vericore-automata`, `web/app.js`, and `web/styles.css`) into focused submodules under 500 lines each while preserving 100% of public Rust APIs, CLI subcommands, `#domain=<slug>` deep-links, and all 13 C11/C++20/WASM ABI symbols in `include/vericore.h`.
- Re-licensed the project from MIT to Apache License, Version 2.0 (`LICENSE` and `NOTICE`).

## [1.1.1] - 2026-12-20

### Fixed

- Disabled workspace ThinLTO bitcode embedding during the Linux ELF `staticlib` C-ABI build in `scripts/build_cdylib.py` (`CARGO_PROFILE_RELEASE_LTO=false`, `CARGO_PROFILE_RELEASE_EMBED_BITCODE=false`) and added archive index regeneration (`ranlib` + `--start-group`/`--end-group`) so GNU `ld` resolves all 13 `vericore_ffi_*` and `vericore_wasm_*` symbols on Linux release runners.

## [1.1.0] - 2026-12-20

### Added

- Added `delegated-mcp-ifc` (`vericore-ifc`, `DelegatedMcpIfc`), `lyapunov-lean4` + `cad-peg-safety` (`vericore-cps`, `LyapunovLean4`, `CadPegSafety`), and `compositional-grid-synth` (`vericore-automata`, `CompositionalGridSynth`), expanding the proof kernel to 861 exported constructive Lean 4.36.0 theorems (933 total declarations) across 13 proof libraries and 363,113 deterministic Rust checks across 10 domains.
- Added pointer-free C11/C++20 shared library header `include/vericore.h`, native `.dll`/`.so`/`.dylib` builder `scripts/build_cdylib.py`, `vericore invoke` CLI RPC bridge, `vericore demo pipeline`, `vericore explain`, and cross-suite deep-links to `physdeck` and `invaria`.

## [1.0.0] - 2026-12-18

### Added

- Initial unified zero-dependency Rust workspace and constructive Lean 4.36.0 verification suite with SARIF 2.1.0 SHA-256 Merkle certification and offline WebAssembly browser studio.
