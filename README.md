# VeriCore

<p>
  <a href="https://github.com/zuhalsicim/vericore/releases/latest"><img src="https://img.shields.io/github/v/release/zuhalsicim/vericore" alt="Latest Release"></a>
  <a href="https://zuhalsicimkaradavut.com/vericore/"><img src="https://img.shields.io/badge/Live%20Demo-vericore-1d4ed8" alt="Live Demo"></a>
  <a href="https://github.com/zuhalsicim/vericore/actions/workflows/ci.yml"><img src="https://github.com/zuhalsicim/vericore/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://codecov.io/gh/zuhalsicim/vericore"><img src="https://codecov.io/gh/zuhalsicim/vericore/graph/badge.svg" alt="Codecov"></a>
  <a href="https://www.bestpractices.dev/projects/18923"><img src="https://www.bestpractices.dev/projects/18923/badge" alt="OpenSSF Best Practices"></a>
  <a href="lean/lean-toolchain"><img src="https://img.shields.io/badge/Lean-4.36.0-1B6B73.svg" alt="Lean 4.36.0"></a>
  <a href="Cargo.toml"><img src="https://img.shields.io/badge/Rust-forbid(unsafe__code)-000000.svg?logo=rust" alt="Safe Rust"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache_2.0-1B6B73.svg" alt="License: Apache-2.0"></a>
  <a href="https://codespaces.new/zuhalsicim/vericore"><img src="https://img.shields.io/badge/Open_in-GitHub_Codespaces-black?logo=github" alt="Open in GitHub Codespaces"></a>
</p>

<p align="center">
  <a href="https://zuhalsicimkaradavut.com/vericore/"><img src="docs/vericore-hero.png" alt="VeriCore: 861 constructive Lean 4.36.0 theorems, 13 zero-unsafe zero-dependency Rust crates, C11/WASM ABI, and SARIF 2.1.0 certifier" width="100%"></a>
</p>

`vericore` (`v1.2.0`) is a zero-dependency verification kernel for systems, formal-methods, robotics, and security engineering teams. It pairs **861 exported constructive Lean 4.36.0 theorems** (`0 sorryAx`, `0 Classical.choice`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`) with a **13-crate `#![forbid(unsafe_code)]` Rust workspace** (`0` external `crates.io` packages in `Cargo.lock`) and a pointer-free **C11/C++20 shared-library ABI (`include/vericore.h`)**.

- **Try in 0 seconds (live WebAssembly studio):** [https://zuhalsicimkaradavut.com/vericore/](https://zuhalsicimkaradavut.com/vericore/) · [Hugging Face Space](https://huggingface.co/spaces/ZuhalSicim/vericore)
- **Download SLSA-attested CLI binaries, shared libraries, and `.wasm`:** [GitHub Releases (`v1.2.0`)](https://github.com/zuhalsicim/vericore/releases) (Linux `.so`, macOS `.dylib`, Windows `.dll`, CLI, and WebAssembly; no Rust or Lean install required)
- **Zero supply-chain footprint:** `Cargo.lock` contains zero third-party crates, every Rust module compiles under `#![forbid(unsafe_code)]`, and all release artifacts ship under `Apache-2.0` (`LICENSE` and `NOTICE`).

## What It Is For

1. **VMM/virtio and Vulkan memory bounds without external crate bloat:** Vendor `vericore-virtio` and `vericore-gpu-alloc` directly into hypervisors, device models, or graphics engines to block cyclic split-virtqueue descriptor chains, `offset + len` `u64::MAX` DMA/MMIO wraparound (`usbvfiod#381`), and linear/optimal `bufferImageGranularity` page aliasing without pulling transitive dependencies into audited builds.
2. **CI gate blocking Lean 4 proof bypasses with GitHub SARIF 2.1.0:** Run `vericore certify` in CI to strip Lean comments and string literals before scanning for `sorry` (`VC002`), kernel-bypass tokens (`VC003`: `@[extern]`, `@[implemented_by]`, `@[csimp]`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `Classical.choice`), user `axiom` declarations (`VC004`), and Rust `unsafe` tokens (`VC001`), emitting a deterministic SARIF 2.1.0 report with a SHA-256 Merkle digest.
3. **Exact rational `L D L^T` and Frechet certificates for control, robotics, and probabilistic AI:** Replace floating-point tolerance checks on candidate Sum-of-Squares Lyapunov Gram matrices, Whitney peg-in-hole contact wrenches, and cross-service reliability bounds with exact 128-bit GCD-normalized rationals that either certify positive definiteness or emit a concrete rational counterexample witness `x` with `x^T G x < 0`.
4. **Multi-agent MCP taint tracking and archive extraction guards:** Enforce a 4-point confidentiality lattice across delegated subagent tool calls (`vericore-ifc`) so returning subagents cannot launder `Secret` taint into public sinks even when a human clicks approve, and block lexical archive symlink escapes (`sub/link -> ../../etc/passwd`, `sonar-scanner-cargo#83`) before touching the filesystem.

## How VeriCore Compares to Existing Tools

| Capability | VeriCore (`v1.2.0`) | Raw `lake build` Only | `Kani` / `Z3` SMT Solvers | Typical Crates.io Libraries (50+ Transitive Deps) | Runtime `assert!` Checks |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Mathematical proof for unbounded state invariants | Constructive Lean 4.36.0 proofs (861 public theorems) | Yes, if axioms and attributes are audited separately | Bounded unwinding or SMT decidable theories | Rare | No |
| Blocks `@[extern]`, `native_decide`, `Classical.choice`, and custom `axiom` bypasses | Built into `vericore certify` (`VC001`..`VC004`) + `AxiomCheck.lean` | Not checked by `lake build` alone | N/A | N/A | N/A |
| Production runtime footprint | `0` external crates, `#![forbid(unsafe_code)]`, C11/C++20/WASM ABI | Proof-time tool, not an embeddable C/Rust library | Verification-time harness, not an embeddable runtime | Pulls 50+ third-party crates into `Cargo.lock` | Zero deps, but crashes or misses silent wraparound |
| Exact rational counterexample witnesses (`L D L^T`, Frechet) | Deterministic `i128` rational witness in microseconds | Manual proof scripting | Solver model after SAT/SMT encoding | IEEE-754 floats susceptible to `-1e-6` false-PSD acceptance | Boolean failure without rational witness |
| Offline browser & SARIF 2.1.0 CI artifact out of the box | Prebuilt `.wasm`, ES module studio, and SARIF 2.1.0 Merkle root | Manual setup | Separate CI runner plugins | Not included | Not included |

## Drop Into Rust, C11/C++20, Python `ctypes`, or GitHub Actions CI in 3 Lines

### Rust (`Cargo.toml` + 3 lines, 0 transitive dependencies)

```toml
[dependencies]
vericore = { git = "https://github.com/zuhalsicim/vericore", tag = "v1.2.0" }
```

```rust
use vericore::{cps::{parse_gram_matrix, verify_psd_ldlt, LdltOutcome}, virtio::CheckedMmioRegion};
assert!(!CheckedMmioRegion::new(0x1000, 256, false).unwrap().contains_access(u64::MAX - 3, 8, false));
assert!(matches!(verify_psd_ldlt(&parse_gram_matrix("1, 1; 1, 999999/1000000").unwrap()).unwrap(), LdltOutcome::Refuted { .. }));
```

### C11 / C++20 (`include/vericore.h`)

```cpp
#include "vericore.h"
auto ok_mmio = vericore_ffi_mmio_contains_access(0x1000, 256, 0, UINT64_MAX - 3, 8, 0); // returns 0
std::string cert_json = vericore::invoke("ldlt\n0\n1, 1; 1, 999999/1000000");          // {"ok":true,"isPsd":false,...}
```

### Python (`ctypes`, standard library only)

```python
import ctypes
lib = ctypes.CDLL("./target/release/libvericore_wasm.so")  # or .dylib / vericore_wasm.dll
assert lib.vericore_ffi_barrett_reduce(ctypes.c_int16(32000)) == -1290
```

### GitHub Actions CI (`vericore certify` -> SARIF 2.1.0)

```yaml
- run: curl -fsSL https://github.com/zuhalsicim/vericore/releases/download/v1.2.0/vericore-v1.2.0-x86_64-unknown-linux-gnu.tar.gz | tar -xz
- run: ./vericore-v1.2.0-x86_64-unknown-linux-gnu/vericore certify --lean-dir lean --crates-dir crates --format sarif --output vericore.sarif
- uses: github/codeql-action/upload-sarif@v3
  with: { sarif_file: vericore.sarif }
```

## Ten Verified Modules

The Lean 4.36.0 kernel contains 861 public theorems (933 total theorem declarations including 72 file-private helpers) across 13 proof libraries. The Rust workspace runs 363,113 deterministic checks across 10 domain crates, paired with [`invaria`](https://github.com/zuhalsicim/invaria) (Python Array API and Arrow gates) and [`physdeck`](https://zuhalsicimkaradavut.com/physdeck/#deck=trace-inspector&seed=42) (visual Lyapunov wedge and 4 KB Vulkan page-aliasing replay).

| Module | Mechanism | Failure Mode Caught | Lean 4 Libraries (Public Theorems) | Rust Crate |
| :--- | :--- | :--- | :--- | :--- |
| `crypto` | Branchless integer masks, full-slice XOR/OR folds, and wrapping ML-KEM (`q = 3329`) Barrett and Montgomery reductions | Early-return byte comparisons leaking matching secret prefix length via timing, and signed `i16` Barrett overflow past `\|x\| > 31625` | `LibcruxVerify` (75) | `vericore-crypto` |
| `gpu-alloc` | Sorted free-list GPU sub-allocator with `bufferImageGranularity` page checks and binary-searched coalescing | Placing a linear buffer and an optimal-tiled texture on the same 4096 B granularity page, or leaking blocks on drain | `GpuSuballocVerify` (57) | `vericore-gpu-alloc` |
| `virtio` | 16-bit wrapping split-virtqueue indices, fuel-bounded descriptor walking, and subtraction-form DMA and MMIO BAR checks | Cyclic guest descriptor chains (`0 -> 1 -> 2 -> 0`) hanging host I/O threads, and `offset + len` wrapping `u64::MAX` (`usbvfiod#381`) | `L4VirtioVerify` (32) | `vericore-virtio` |
| `prob` | Exact GCD-normalized `i128` rationals and Frechet-Boole interval constraint propagation | Assuming `P(A) * P(B)` independence on correlated failures, or accepting contradictory cross-service probability bounds | `ProbConsistencyGuard` (71) | `vericore-prob` |
| `storage` | 3-phase commit-time OCC re-validation, selective dirty-bit clearing, and rank-sorted distributed saga log replay | Batch writeback TOCTOU clobbers, wiping dirty flags on rejected pages, and out-of-order `UndoFailed` crash logs | `ClawVMVerify` (12), `StenoAudit` (17) | `vericore-storage` |
| `sql` | Kleene strong three-valued logic (`True`, `False`, `Unknown`), schema-gated `NOT IN` rewrite checks, and outer `AND` RLS filters | Rewriting `NOT IN` to `NOT EXISTS` over nullable columns (silently changing returned rows on `NULL`) and `OR` filter bypasses | `SqlRewriteGuard` (28) | `vericore-sql` |
| `automata` | 64-cells-per-word SWAR cellular automata, reversible 2D Margolus HPP lattice gas, Landauer erasure audits, dihedral `D4` 2D grid synthesis pruning, and FIPS 180-4 SHA-256 | Microscopic bit loss hidden behind smooth macroscopic entropy curves, and redundant or incomplete `D4` symmetry pruning in grid program synthesis | `Finitum` (106), `CompositionalGridSynth` (158) | `vericore-automata` |
| `circuit` | Pre-unroll adjacent and disjoint-wire commuting cancellation for self-inverse 1q, 2q, and 3q gates (`X`, `CX`, `SWAP`, `CCX`, `CSWAP`) | Unrolling 3-qubit Toffoli or Fredkin gates into 15+ 1q/2q Clifford+T gates before cancelling commuting 3-qubit pairs (`Qiskit/qiskit#17753`) | `CircuitVerify` (38) | `vericore-circuit` |
| `ifc` | 4-point confidentiality lattice taint tracking across subagent delegation/return, monotone capability intersection, and lexical symlink escape validation | Laundering `Secret` taint through a returning subagent, human approval overriding lattice/capability bounds, and `sub/link -> ../../etc/passwd` archive escapes (`sonar-scanner-cargo#83`) | `DelegatedMcpIfc` (64) | `vericore-ifc` |
| `cps` | Exact 128-bit rational (`QRat`) division-only symmetric `L D L^T` Sum-of-Squares Gram factorization and Whitney two-point peg-insertion safety shield | IEEE-754 SDP tolerances accepting candidate Lyapunov matrices with small negative pivots, and per-axis force clamps jamming tight-clearance pegs | `LyapunovLean4` (93), `CadPegSafety` (110) | `vericore-cps` |

## Workspace Architecture

Every Rust, JavaScript, and CSS source module in `vericore` is organized into focused files under 500 lines. See [ARCHITECTURE.md](ARCHITECTURE.md) for the full dataflow diagram, FFI symbol-aliasing mechanism, and domain extension guide.

- `lean/`: 13 constructive Lean 4.36.0 proof libraries and `Vericore/AxiomCheck.lean`.
- `crates/vericore-*`: 10 zero-dependency domain crates, `vericore` umbrella crate (`crates/vericore/tests/`), `vericore-cli` (`args`, `certify`, `rust_scan`, `sarif`, `self_test`, `invoke`, `explain`, `demo/*`), and `vericore-wasm` (`ffi`, `json`, `rpc`, `domains/*`).
- `include/vericore.h`: frozen 13-symbol C11/C++20 byte-buffer and scalar fast-path header.
- `examples/` and `benchmarks/`: runnable C11, C++20, Python `ctypes`, and Rust examples plus `benchmarks/bench_kernels.rs`.
- `web/`: modular ES-module browser studio (`web/js/*`, `web/css/*`) compiled into `web/dist/` by `scripts/build_web.py`.

## Benchmarks and Examples

Run the multi-language examples and zero-dependency release benchmarks locally:

```bash
# Run all 10 domains + focused Lyapunov LDLT and Whitney peg-shield examples
cargo run -p vericore --example quickstart_all_domains
cargo run -p vericore --example lyapunov_and_whitney_cps

# Build native C11/C++20 shared library and run Rust, Python ctypes, C11, and C++20 examples
python3 scripts/build_cdylib.py
python3 scripts/test_examples.py

# Run zero-dependency kernel throughput benchmarks (SWAR Rule 30, ML-KEM Barrett, Vulkan sub-alloc, exact LDLT)
cargo run --release -p vericore --example bench_kernels

# Interactive CLI side-by-side demos and 5-stage cross-domain pipeline
cargo run -p vericore-cli -- demo
cargo run -p vericore-cli -- demo pipeline
```

## Reproducing Proofs and Certificates

```bash
# 1. Verify Apache-2.0 SPDX headers and pure LF line endings
python3 scripts/check_spdx.py

# 2. Check all 13 Lean 4.36.0 libraries and enforce 0 sorryAx / 0 Classical.choice
cd lean && lake build && lake env lean Vericore/AxiomCheck.lean && cd ..

# 3. Format, lint, test, and emit SARIF 2.1.0 verification certificate
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
cargo run -p vericore-cli -- certify --lean-dir lean --crates-dir crates --format sarif --output vericore-certificate.sarif

# 4. Build web/dist/ (vericore_wasm.wasm, theorems.json, vericore-certificate.sarif)
rustup target add wasm32-unknown-unknown
python3 scripts/build_web.py
```

## Scope and Limits

The Lean 4.36.0 theorems verify the discrete mathematical models and state-transition invariants implemented by the Rust crates, and continuous integration audits `Vericore/AxiomCheck.lean` and `vericore certify` (`VC001` through `VC004`) to reject `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `native_decide`, user `axiom` items, and `@[extern]` / `@[implemented_by]` / `@[csimp]` attributes. Several real-world effects sit outside that formal boundary:

- **No machine-code equivalence proof between Lean and LLVM/WASM output.** The Rust crates mirror the Lean definitions directly and are checked against 363,113 differential and exhaustive cases (such as all 65,536 `i16` ML-KEM inputs and all 9,331 length-5 saga traces), rather than being extracted through a verified compiler backend.
- **Physical side channels and microarchitectural timing.** `LibcruxVerify` proves source-level branchlessness and full-slice bitwise folding over fixed-width integers. It does not model LLVM backend instruction selection, variable-latency silicon multipliers, cache-line contention, or OS scheduler interrupts.
- **Hardware MMU/IOMMU enforcement and OS filesystem races.** `GpuSuballocVerify` and `L4VirtioVerify` check offset alignment, `bufferImageGranularity` page separation, ring wraparound, and subtraction-form DMA/MMIO bounds before slice access; PCIe IOMMU page tables and Vulkan driver submission locks remain the caller's responsibility. Similarly, `validate_archive_entry_path` checks lexical archive paths and relative symlink depth prior to extraction; callers extracting onto live shared directories must still open files with `O_NOFOLLOW` or directory-descriptor confinement against concurrent host-side TOCTOU swaps.
- **Finite precision and idealized contact/ODE models.** `ProbConsistencyGuard` and `vericore-cps` use exact `i128` rationals and explicitly return arithmetic overflow errors when denominators exceed 128 bits. `LyapunovLean4` and `CadPegSafety` certify polynomial ODE vector fields and quasi-static two-point Coulomb contact mechanics rather than unmodeled structural compliance or sensor delay. `SqlRewriteGuard` models core Kleene three-valued predicates, `NOT IN` / `NOT EXISTS`, `COALESCE`, `IS DISTINCT FROM`, and conjunctive RLS filters rather than vendor-specific SQL coercions or collations.

## Related Verification & Scientific Computing Suites

- **Blackwell `sm_120` Precision Atlas & Interactive Browser Labs:** [Blackwell sm_120 Atlas](https://zuhalsicimkaradavut.com/blackwell-atlas/) · [Raw HF Dataset](https://huggingface.co/datasets/ZuhalSicim/blackwell-sciml-precision-bench) · [All Interactive Labs & Portfolio](https://zuhalsicimkaradavut.com/)
- **Core Suites:** [invaria](https://github.com/zuhalsicim/invaria) (`v1.3.0`) · [sql-rewrite-scorecard](https://github.com/zuhalsicim/sql-rewrite-scorecard) (`v1.8.0`, [Interactive SQL 3VL Lab](https://zuhalsicimkaradavut.com/sql-null/)) · [vericore](https://github.com/zuhalsicim/vericore) ([WASM Kernel](https://zuhalsicimkaradavut.com/vericore/)) · [tunnel-taught](https://github.com/zuhalsicim/tunnel-taught) ([WebGPU Wind Tunnel](https://zuhalsicimkaradavut.com/tunnel-taught/)) · [when-tests-pass](https://github.com/zuhalsicim/when-tests-pass) ([WASM Mysteries](https://zuhalsicimkaradavut.com/when-tests-pass/)) · [physdeck](https://github.com/zuhalsicim/physdeck)
- **Blackwell `sm_120` Domain Audits:** [volumetric-dose-audit](https://github.com/zuhalsicim/volumetric-dose-audit) · [qec-lindblad-audit](https://github.com/zuhalsicim/qec-lindblad-audit) · [causal-tipping-audit](https://github.com/zuhalsicim/causal-tipping-audit) · [federated-clinical-audit](https://github.com/zuhalsicim/federated-clinical-audit) · [ecmwf-s2s-quest](https://github.com/zuhalsicim/ecmwf-s2s-quest)

If this project helped catch a silent bug or inspired a check in your workflow, starring the repository helps others find it. More interactive labs and write-ups live at [zuhalsicimkaradavut.com](https://zuhalsicimkaradavut.com/).

## License

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Multi-Architecture Bare-Metal Verification

Verified on 2026-12-29 across bare-metal GCC Compile Farm hardware (including two independent big-endian architectures: IBM `s390x` and POWER10 `ppc64`) with `cargo test --workspace` and strict C11 header compilation (`gcc -std=c11 -Wall -Wextra include/vericore.h`):

| Host | Architecture | Endianness | Toolchain | Result |
| :--- | :--- | :--- | :--- | :--- |
| `cfarm192` | `s390x` (IBM Z) | Big-endian | `rustc 1.93.1` / Ubuntu 26.04 | 85 passed, 0 failed + C11 header PASS |
| `cfarm121` | `ppc64` (POWER10) | Big-endian | `rustc 1.99.1` / Debian forky | 85 passed, 0 failed + C11 header PASS |
| `cfarm103` | `aarch64` (Apple M1) | Little-endian | `rustc 1.97.1` / Asahi Debian | 85 passed, 0 failed + C11 header PASS |
| `cfarm95` | `riscv64` (RVV 1.0) | Little-endian | `gcc 14.2.0` / Debian 13.8 | C11 header PASS |
| `cfarm29` | `ppc64le` (POWER9) | Little-endian | `gcc 14.2.0` / Debian 13.8 | C11 header PASS |
