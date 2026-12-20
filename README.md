# VeriCore

`vericore` (`v1.0.3`) pairs 436 exported constructive Lean 4.36.0 theorems (`lean/`, zero `sorryAx`, zero `Classical.choice`) with an 11-crate safe Rust workspace (`crates/`, `unsafe_code = "forbid"`, zero external `crates.io` dependencies). Each module models a concrete systems or scientific computing bug where ordinary unit tests pass on common inputs and fail on a boundary condition, null state, or concurrent interleaving.

- Interactive browser version (WebAssembly): https://zuhalsicimkaradavut.com/vericore/ and https://huggingface.co/spaces/ZuhalSicim/vericore
- Prebuilt CLI binaries, WebAssembly module, and SARIF 2.1.0 certificate: https://github.com/zuhalsicim/vericore/releases

## Eight Modules

The Lean kernel contains 436 public theorems (479 total theorem declarations including 43 file-private helpers) across 9 libraries. The Rust crates execute 361,869 deterministic checks in roughly 3.1 ms natively (~16.5 ms in WebAssembly).

| Module | Mechanism | Failure Mode Caught | Lean 4 Library (Public Theorems) | Rust Crate |
| :--- | :--- | :--- | :--- | :--- |
| `crypto` | Branchless integer masks, full-slice XOR/OR folds, and wrapping ML-KEM (`q = 3329`) Barrett and Montgomery reductions | Early-return byte comparisons leaking matching secret prefix length via timing, and signed `i16` Barrett overflow past `\|x\| > 31625` | `LibcruxVerify` (75) | `vericore-crypto` |
| `gpu-alloc` | Sorted free-list GPU sub-allocator with `bufferImageGranularity` page checks and binary-searched coalescing | Placing a linear buffer and an optimal-tiled texture on the same 4096 B granularity page, or leaking blocks on drain | `GpuSuballocVerify` (57) | `vericore-gpu-alloc` |
| `virtio` | 16-bit wrapping split-virtqueue indices, fuel-bounded descriptor walking, and subtraction-form DMA range checks | Cyclic guest descriptor chains (`0 -> 1 -> 2 -> 0`) hanging host I/O threads, and `addr + len` wrapping `u64::MAX` | `L4VirtioVerify` (32) | `vericore-virtio` |
| `prob` | Exact GCD-normalized `i128` rationals and Frechet-Boole interval constraint propagation | Assuming `P(A) * P(B)` independence on correlated failures, or accepting contradictory cross-service probability bounds | `ProbConsistencyGuard` (71) | `vericore-prob` |
| `storage` | 3-phase commit-time OCC re-validation, selective dirty-bit clearing, and rank-sorted distributed saga log replay | Batch writeback TOCTOU clobbers, wiping dirty flags on rejected pages, and out-of-order `UndoFailed` crash logs | `ClawVMVerify` (12), `StenoAudit` (17) | `vericore-storage` |
| `sql` | Kleene strong three-valued logic (`True`, `False`, `Unknown`), schema-gated `NOT IN` rewrite checks, and outer `AND` RLS filters | Rewriting `NOT IN` to `NOT EXISTS` over nullable columns (silently changing returned rows on `NULL`) and `OR` filter bypasses | `SqlRewriteGuard` (28) | `vericore-sql` |
| `automata` | 64-cells-per-word SWAR cellular automata, reversible second-order and 2D Margolus HPP lattice gas, Landauer erasure audits, and FIPS 180-4 SHA-256 | Microscopic bit loss or state collisions hidden behind smooth macroscopic entropy curves | `Finitum` (106) | `vericore-automata` |
| `circuit` | Pre-unroll adjacent and disjoint-wire commuting cancellation for self-inverse 1q, 2q, and 3q gates (`X`, `CX`, `SWAP`, `CCX`, `CSWAP`) | Unrolling 3-qubit Toffoli or Fredkin gates into 15+ 1q/2q Clifford+T gates before cancelling commuting 3-qubit pairs (`Qiskit/qiskit#17753`) | `CircuitVerify` (38) | `vericore-circuit` |

## Usage

### Command Line

Run `vericore` from a prebuilt release binary or through Cargo:

```bash
# Side-by-side comparison of unchecked code vs checked Rust kernels
vericore demo
vericore demo sql

# Plain-language bug note, Lean theorem references, and 5-line Rust example
vericore explain sql
vericore explain gpu-alloc

# Run all 361,869 deterministic checks across the 8 crates
vericore self-test

# Audit Lean and Rust trees (0 sorry, 0 unsafe) and emit a SHA-256 Merkle certificate
vericore certify --lean-dir lean --format sarif --output vericore-certificate.sarif
```

### Rust Library (`vericore`)

Add the single umbrella crate in `Cargo.toml`:

```toml
[dependencies]
vericore = { git = "https://github.com/zuhalsicim/vericore", tag = "v1.0.3" }
```

```rust
use vericore::crypto::{barrett_reduce, ct_is_all_zero_slice};
use vericore::gpu_alloc::{ResourceKind, SubAllocator};
use vericore::sql::{check_not_in_to_not_exists_soundness, sql_not_in, Val3};

let mut gpu = SubAllocator::new(65_536, 4096).unwrap();
let buf = gpu.alloc(100, 16, ResourceKind::Linear).unwrap();
let img = gpu.alloc(128, 256, ResourceKind::Optimal).unwrap();
assert_eq!((buf.offset, img.offset), (0, 4096));
assert_eq!((ct_is_all_zero_slice(&[0u8; 32]), barrett_reduce(32_000)), (1, -1290));
assert!(!check_not_in_to_not_exists_soundness(false, true));
assert_eq!(sql_not_in(Some(1), &[Some(2), None]), Val3::Unknown);
```

### Reproducing Proofs and the WebAssembly Page

```bash
# 1. Check all 9 Lean 4.36.0 libraries and enforce 0 sorryAx / 0 Classical.choice
cd lean && lake build && lake env lean Vericore/AxiomCheck.lean && cd ..

# 2. Format, lint, and test all 11 Rust crates
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace

# 3. Build web/dist/ (vericore_wasm.wasm, theorems.json, vericore-certificate.sarif)
rustup target add wasm32-unknown-unknown
python3 scripts/build_web.py
```

## Scope and Limits

The Lean 4.36.0 theorems verify the discrete mathematical models and state-transition invariants implemented by the Rust crates, and continuous integration audits `Vericore/AxiomCheck.lean` to reject `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, and `Lean.trustCompiler`. Several real-world effects sit outside that formal boundary:

- **No machine-code equivalence proof between Lean and LLVM/WASM output.** The Rust crates mirror the Lean definitions directly and are checked against 361,869 differential and exhaustive cases (such as all 65,536 `i16` ML-KEM inputs and all 9,331 length-5 saga traces), rather than being extracted through a verified compiler backend.
- **Physical side channels and microarchitectural timing.** `LibcruxVerify` proves source-level branchlessness and full-slice bitwise folding over fixed-width integers. It does not model LLVM backend instruction selection, variable-latency silicon multipliers, cache-line contention, or OS scheduler interrupts.
- **Hardware MMU/IOMMU enforcement and physical bus state.** `GpuSuballocVerify` and `L4VirtioVerify` check offset alignment, `bufferImageGranularity` page separation, ring wraparound, and guest DMA address bounds before host slice access; actual PCIe IOMMU page tables and Vulkan driver submission locks remain the caller's responsibility.
- **Finite precision and subset coverage.** `ProbConsistencyGuard` uses exact `i128` rationals and explicitly returns arithmetic overflow errors when denominators exceed 128 bits. `SqlRewriteGuard` models core Kleene three-valued predicates, `NOT IN` / `NOT EXISTS`, `COALESCE`, `IS DISTINCT FROM`, and conjunctive RLS filters rather than vendor-specific SQL coercions or collations.

## License

MIT. See [LICENSE](LICENSE).
