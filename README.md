# VeriCore

`vericore` (`v1.1.0`) is a zero-dependency verification kernel for systems, formal-methods, and C++ or Rust engineering teams. It pairs **861 exported constructive Lean 4.36.0 theorems** (`0 sorryAx`, `0 Classical.choice`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`) with a **13-crate `#![forbid(unsafe_code)]` Rust workspace** (`0` external `crates.io` dependencies) and a pointer-free **C11/C++20 header (`include/vericore.h`)**.

- **Try in 0 seconds (live WebAssembly kernel):** [https://zuhalsicimkaradavut.com/vericore/](https://zuhalsicimkaradavut.com/vericore/) · [Hugging Face Space](https://huggingface.co/spaces/ZuhalSicim/vericore)
- **Download single-file CLI binaries & `.wasm`:** [GitHub Releases (`v1.1.0`)](https://github.com/zuhalsicim/vericore/releases) (Windows, Linux, macOS, WebAssembly, no Rust or Lean install required)
- **Drop into Rust, C/C++20, or Lean CI:** `cargo add` (`0` transitive crates), `#include "vericore.h"`, or `vericore certify --lean-dir . --format sarif`

## Why use VeriCore over ad-hoc assertions

1. **Zero supply-chain footprint:** Every Rust crate uses only the Rust standard library (`Cargo.lock` contains zero external packages), making it trivial to vendor into security-critical VMMs, cryptographic libraries, Vulkan engines, or `kmir` Stable MIR verifiers.
2. **Exploit-aware Lean 4 & SARIF 2.1.0 certifier:** `vericore certify` strips comments and string literals before scanning `.lean` trees for `sorry`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `Classical.choice`, and `@[extern]` / `@[implemented_by]` / `@[csimp]` overrides, emitting GitHub Code Scanning / Qodana SARIF 2.1.0 with a SHA-256 Merkle provenance root.
3. **Closed loop with Python and WebGPU trace replay:** Pairs directly with [`invaria`](https://github.com/zuhalsicim/invaria) (Python Array API & Arrow gates) and [`physdeck`](https://zuhalsicimkaradavut.com/physdeck/#deck=trace-inspector&seed=42) (visual Lyapunov wedge and `4 KB` Vulkan page-aliasing replay).

## Ten Modules

The Lean kernel contains 861 public theorems (933 total theorem declarations including 72 file-private helpers) across 13 proof libraries. The Rust workspace executes 363,113 deterministic checks across 10 domain crates.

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

## Usage

### Command Line

Run `vericore` from a prebuilt release binary or through Cargo:

```bash
# Side-by-side comparison of unchecked code vs checked Rust kernels across all 10 domains
vericore demo
vericore demo cps

# 5-stage cross-domain pipeline (IFC -> SQL RLS -> CPS LDLT -> VirtIO MMIO -> SHA-256 Merkle)
vericore demo pipeline

# Plain-language bug note, Lean theorem references, and 5-line Rust example
vericore explain ifc
vericore explain cps

# Run all 363,113 deterministic checks across the 10 domain crates
vericore self-test

# Audit Lean and Rust trees (0 sorry, 0 kernel-bypass exploit tokens, 0 unsafe) and emit SARIF 2.1.0
vericore certify --lean-dir lean --crates-dir crates --format sarif --output vericore-certificate.sarif
```

`vericore certify` strips Lean `--` line comments, nested `/- ... -/` block comments, and string literals before auditing every `.lean` module for both `sorry` placeholders (`VC002`) and kernel-bypass exploit tokens (`VC003`: `@[extern]`, `@[implemented_by]`, `@[csimp]`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and `Classical.choice`).

### Rust Library (`vericore`)

Add the single umbrella crate in `Cargo.toml`:

```toml
[dependencies]
vericore = { git = "https://github.com/zuhalsicim/vericore", tag = "v1.1.0" }
```

```rust
use vericore::cps::{check_whitney_jamming_margin, parse_gram_matrix, verify_psd_ldlt, LdltOutcome, QRat};
use vericore::crypto::{barrett_reduce, ct_is_all_zero_slice};
use vericore::gpu_alloc::{ResourceKind, SubAllocator};
use vericore::ifc::validate_archive_entry_path;
use vericore::sql::{check_not_in_to_not_exists_soundness, sql_not_in, Val3};
use vericore::virtio::CheckedMmioRegion;

let mut gpu = SubAllocator::new(65_536, 4096).unwrap();
let buf = gpu.alloc(100, 16, ResourceKind::Linear).unwrap();
let img = gpu.alloc(128, 256, ResourceKind::Optimal).unwrap();
assert_eq!((buf.offset, img.offset), (0, 4096));
assert_eq!((ct_is_all_zero_slice(&[0u8; 32]), barrett_reduce(32_000)), (1, -1290));
assert!(!CheckedMmioRegion::new(0x1000, 256, false).unwrap().contains_access(u64::MAX - 3, 8, false));
assert!(!check_not_in_to_not_exists_soundness(false, true));
assert_eq!(sql_not_in(Some(1), &[Some(2), None]), Val3::Unknown);
assert!(validate_archive_entry_path("sub/link", Some("../../etc/passwd")).is_err());
let false_psd = parse_gram_matrix("1, 1; 1, 999999/1000000").unwrap();
assert!(matches!(verify_psd_ldlt(&false_psd).unwrap(), LdltOutcome::Refuted { .. }));
assert!(check_whitney_jamming_margin(QRat::parse("1/5").unwrap(), QRat::from_int(10), QRat::from_int(5), QRat::from_int(2), QRat::from_int(6)).unwrap().no_jamming);
```

### C11 and C++20 Byte-Buffer FFI (`include/vericore.h`)

`vericore-wasm` builds as both `cdylib` and `rlib` under `#![forbid(unsafe_code)]`, exposing a pointer-free byte-buffer JSON RPC protocol (`vericore_ffi_reset_input`, `vericore_ffi_push_input_byte`, `vericore_ffi_invoke`, `vericore_ffi_read_output_byte`) alongside scalar fast-path guards (`vericore_ffi_ct_is_all_zero_u64`, `vericore_ffi_barrett_reduce`, `vericore_ffi_mmio_contains_access`, `vericore_ffi_sql_not_in_rewrite_sound`, `vericore_ffi_whitney_no_jamming_i64`). `include/vericore.h` declares the C11 `extern "C"` prototypes and provides an inline C++20 `vericore::invoke(std::string_view cmd)` helper.

### Reproducing Proofs and the WebAssembly Page

```bash
# 1. Check all 13 Lean 4.36.0 libraries and enforce 0 sorryAx / 0 Classical.choice
cd lean && lake build && lake env lean Vericore/AxiomCheck.lean && cd ..

# 2. Format, lint, test, and certify all 13 Rust crates
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
cargo run -p vericore-cli -- certify --lean-dir lean --crates-dir crates

# 3. Build web/dist/ (vericore_wasm.wasm, theorems.json, vericore-certificate.sarif)
rustup target add wasm32-unknown-unknown
python3 scripts/build_web.py
```

## Scope and Limits

The Lean 4.36.0 theorems verify the discrete mathematical models and state-transition invariants implemented by the Rust crates, and continuous integration audits `Vericore/AxiomCheck.lean` and `vericore certify` to reject `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `native_decide`, and `@[extern]` / `@[implemented_by]` / `@[csimp]` attributes. Several real-world effects sit outside that formal boundary:

- **No machine-code equivalence proof between Lean and LLVM/WASM output.** The Rust crates mirror the Lean definitions directly and are checked against 363,113 differential and exhaustive cases (such as all 65,536 `i16` ML-KEM inputs and all 9,331 length-5 saga traces), rather than being extracted through a verified compiler backend.
- **Physical side channels and microarchitectural timing.** `LibcruxVerify` proves source-level branchlessness and full-slice bitwise folding over fixed-width integers. It does not model LLVM backend instruction selection, variable-latency silicon multipliers, cache-line contention, or OS scheduler interrupts.
- **Hardware MMU/IOMMU enforcement and OS filesystem races.** `GpuSuballocVerify` and `L4VirtioVerify` check offset alignment, `bufferImageGranularity` page separation, ring wraparound, and subtraction-form DMA/MMIO bounds before slice access; PCIe IOMMU page tables and Vulkan driver submission locks remain the caller's responsibility. Similarly, `validate_archive_entry_path` checks lexical archive paths and relative symlink depth prior to extraction; callers extracting onto live shared directories must still open files with `O_NOFOLLOW` / directory-descriptor confinement against concurrent host-side TOCTOU swaps.
- **Finite precision and idealized contact/ODE models.** `ProbConsistencyGuard` and `vericore-cps` use exact `i128` rationals and explicitly return arithmetic overflow errors when denominators exceed 128 bits. `LyapunovLean4` and `CadPegSafety` certify polynomial ODE vector fields and quasi-static two-point Coulomb contact mechanics rather than unmodeled structural compliance or sensor delay. `SqlRewriteGuard` models core Kleene three-valued predicates, `NOT IN` / `NOT EXISTS`, `COALESCE`, `IS DISTINCT FROM`, and conjunctive RLS filters rather than vendor-specific SQL coercions or collations.

## License

MIT. See [LICENSE](LICENSE).
