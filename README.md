# VeriCore

[![CI](https://github.com/zuhalsicim/vericore/actions/workflows/ci.yml/badge.svg)](https://github.com/zuhalsicim/vericore/actions/workflows/ci.yml)
[![Live WASM Studio](https://img.shields.io/badge/Live_WASM_Studio-zuhalsicimkaradavut.com%2Fvericore-10b981.svg)](https://zuhalsicimkaradavut.com/vericore/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0_(436_theorems%2C_0_sorry)-blue.svg)](lean/)
[![Rust](https://img.shields.io/badge/Rust-forbid(unsafe__code)%2C_0_deps-orange.svg)](crates/)
[![License: MIT](https://img.shields.io/badge/License-MIT-slate.svg)](LICENSE)

**Try Live in Browser:** https://zuhalsicimkaradavut.com/vericore/

`vericore` (`v1.0.0`) is a proof-carrying systems and scientific computing verification suite. It pairs 436 exported constructive Lean 4.36.0 theorems across 479 total declarations (`lean/`, with zero `sorryAx` and zero `Classical.choice`) with an 11-crate safe Rust workspace (`crates/`, including a zero-dependency `wasm32-unknown-unknown` browser kernel). Every Rust crate builds exclusively on the Rust standard library (`std` and `core`) with zero external `crates.io` dependencies and workspace-level `unsafe_code = "forbid"` enforcement.

You do not need to install Rust or read Lean 4 to try `vericore`. Open the live WebAssembly studio in your browser, download a prebuilt CLI binary from [GitHub Releases](https://github.com/zuhalsicim/vericore/releases), or depend on the single `vericore` Rust crate directly.

## Zero-Install Live Browser Studio and Prebuilt Releases

- **Interactive WebAssembly Studio**: Visit https://zuhalsicimkaradavut.com/vericore/ to run all 361,869 differential invariant checks locally in your browser, test custom inputs across all eight domains side by side against naive implementations, download the SARIF 2.1.0 verification certificate, and search all 436 exported Lean 4.36.0 theorems.
- **Prebuilt CLI Releases (Linux, Windows, macOS)**: Download standalone archives (`vericore`, `vericore_wasm.wasm`, `vericore-certificate.sarif`, and `SHA256SUMS.txt`) from https://github.com/zuhalsicim/vericore/releases.
- **One-Click Dev Container / GitHub Codespaces**: `.devcontainer/devcontainer.json` preconfigures Rust, `wasm32-unknown-unknown`, `elan` with Lean `4.36.0`, and the static web studio build.

## 30-Second Tour (`vericore demo` and `vericore explain`)

Run `vericore` with no arguments for a scannable quickstart guide, run live side-by-side Naive-vs-VeriCore bug demonstrations, or inspect any domain in plain English:

```bash
# Print the quickstart and subcommand guide
cargo run -p vericore-cli

# Run live Naive-vs-VeriCore bug comparisons across all 8 domains (or pick one)
cargo run -p vericore-cli -- demo
cargo run -p vericore-cli -- demo sql

# Read plain-English explanations of the bug, Lean 4.36.0 proofs, and 5-line Rust usage
cargo run -p vericore-cli -- explain sql
cargo run -p vericore-cli -- explain gpu-alloc

# Run all 361,869 release-mode differential invariant checks (~3.1 ms native, ~16.5 ms WASM)
cargo build --release -p vericore-cli
./target/release/vericore self-test
```

## Single-Dependency Rust Quickstart

Add the umbrella crate `vericore` to your `Cargo.toml`:

```toml
[dependencies]
vericore = { git = "https://github.com/zuhalsicim/vericore", tag = "v1.0.0" }
```

Use any of the eight verified engines from one clean namespace:

```rust
use vericore::crypto::{barrett_reduce, ct_is_all_zero_slice};
use vericore::gpu_alloc::{ResourceKind, SubAllocator};
use vericore::sql::{check_not_in_to_not_exists_soundness, sql_not_in, Val3};

let mut gpu = SubAllocator::new(65_536, 4096).unwrap();
let buf = gpu.alloc(100, 16, ResourceKind::Linear).unwrap();
let img = gpu.alloc(128, 256, ResourceKind::Optimal).unwrap();
assert_eq!((buf.offset, img.offset), (0, 4096)); // isolated across 4096 B Vulkan pages
assert_eq!((ct_is_all_zero_slice(&[0u8; 32]), barrett_reduce(32_000)), (1, -1290));
assert!(!check_not_in_to_not_exists_soundness(false, true));
assert_eq!(sql_not_in(Some(1), &[Some(2), None]), Val3::Unknown);
```

To run a complete ~80-line tour exercising all eight modules in one binary:

```bash
cargo run -p vericore --example quickstart
```

## Architecture

```mermaid
flowchart TD
    subgraph Lean["Lean 4.36.0 Proof Kernel (lean/)"]
        L1["LibcruxVerify"]
        L2["GpuSuballocVerify"]
        L3["L4VirtioVerify"]
        L4["ProbConsistencyGuard"]
        L5["ClawVMVerify + StenoAudit"]
        L6["SqlRewriteGuard"]
        L7["Finitum"]
        L8["CircuitVerify"]
        LAX["Vericore/AxiomCheck.lean (0 sorryAx, 0 Classical.choice)"]
        L1 --> LAX
        L2 --> LAX
        L3 --> LAX
        L4 --> LAX
        L5 --> LAX
        L6 --> LAX
        L7 --> LAX
        L8 --> LAX
    end

    subgraph Rust["Zero-Dependency Safe Rust Workspace (11 crates)"]
        R1["vericore-crypto"]
        R2["vericore-gpu-alloc"]
        R3["vericore-virtio"]
        R4["vericore-prob"]
        R5["vericore-storage"]
        R6["vericore-sql"]
        R7["vericore-automata (SWAR + FIPS 180-4 SHA-256)"]
        R8["vericore-circuit"]
        UMB["vericore (single-dependency umbrella crate)"]
        WASM["vericore-wasm (safe byte-buffer WebAssembly kernel)"]
        CLI["vericore-cli (demo, explain, list-domains, self-test, certify)"]
        R1 --> UMB
        R2 --> UMB
        R3 --> UMB
        R4 --> UMB
        R5 --> UMB
        R6 --> UMB
        R7 --> UMB
        R8 --> UMB
        UMB --> WASM
        R1 --> CLI
        R2 --> CLI
        R3 --> CLI
        R4 --> CLI
        R5 --> CLI
        R6 --> CLI
        R7 --> CLI
        R8 --> CLI
    end

    LAX -. "SHA-256 Merkle scan + theorem count" .-> CLI
    CLI --> CERT["Proof-Carrying Certificate (JSON, Markdown, SARIF 2.1.0)"]
    WASM --> STUDIO["Live Browser Studio (web/ -> GitHub Pages)"]
    CERT --> STUDIO
```

## All Eight Verified Domains in Plain English

1. **`crypto` (`vericore::crypto`, `LibcruxVerify`)**: Ordinary slice zero checks stop at the first nonzero byte, leaking secret prefix lengths through timing, and naive signed 16-bit ML-KEM (`q = 3329`) Barrett multiplication overflows `i16` when `|x| > 31625`. `vericore::crypto` provides branchless constant-time masks, selection, conditional swaps, full-slice zero checks, and wrapping Barrett and Montgomery reductions verified across all 65,536 `i16` inputs.
2. **`gpu-alloc` (`vericore::gpu_alloc`, `GpuSuballocVerify`)**: Aligning GPU allocations solely to byte alignment can place a linear buffer and an optimal-tiled image on the same `bufferImageGranularity` page (such as 4096 bytes), corrupting tiled image memory. `vericore::gpu_alloc` enforces overflow-checked alignment, `O(log N)` neighbor page separation, binary-searched in-place free-list coalescing, and full single-block recovery when drained.
3. **`virtio` (`vericore::virtio`, `L4VirtioVerify`)**: An untrusted guest VM sharing a split virtqueue with the host can craft a cyclic descriptor chain to hang host I/O threads or send `addr = u64::MAX - 15` so `addr + len <= region_end` wraps past zero. `vericore::virtio` verifies 16-bit modular ring indices, halts on any cycle or out-of-bounds descriptor within `queue_size` steps, and checks guest-to-host DMA containment without integer overflow.
4. **`prob` (`vericore::prob`, `ProbConsistencyGuard`)**: Multiplying marginal estimates `P(A) * P(B)` assumes independence and underestimates correlated failure risk, while floating-point rounding hides narrow contradictions across separate service priors. `vericore::prob` computes exact GCD-normalized `i128` rational Frechet-Boole interval bounds and emits an explicit conflict witness whenever no valid joint distribution can satisfy all modules.
5. **`storage` (`vericore::storage`, `ClawVMVerify` and `StenoAudit`)**: Validating a writeback batch up front without re-checking versions at commit time lets stale entries overwrite earlier batch commits, and clearing all batch dirty flags loses writes whose pages were rejected. `vericore::storage` enforces 3-phase commit-time OCC re-validation, selective dirty-bit preservation, budget-safe frontier block selection, and monotonic distributed `Steno` saga log replay.
6. **`sql` (`vericore::sql`, `SqlRewriteGuard`)**: Rewriting `WHERE x NOT IN (SELECT y FROM t)` to `NOT EXISTS` changes query results whenever `t` contains `NULL` (`NOT IN` evaluates to Kleene `Unknown` and drops the row, while `NOT EXISTS` keeps it), and naive `WHERE` concatenation lets `OR 1=1` bypass tenant filters. `vericore::sql` gates `NOT IN` rewrites on verified `NOT NULL` and integer-affinity schema checks and enforces outer `AND` Row-Level Security conjunction across all three-valued predicates.
7. **`automata` (`vericore::automata`, `Finitum`)**: Macroscopic entropy plots can hide subtle bit loss or irreversible state collisions in discrete physical simulations. `vericore::automata` provides 64-cells-per-word SWAR cellular automata obeying a strict `c <= 1` causal light cone, exact bit-for-bit time-reversible second-order and 2D Margolus HPP lattice-gas dynamics, Landauer bit-erasure heat audits, and zero-dependency FIPS 180-4 SHA-256.
8. **`circuit` (`vericore::circuit`, `CircuitVerify`)**: Unrolling 3-qubit Toffoli (`CCX`) or Fredkin (`CSWAP`) gates into 15+ single- and two-qubit Clifford+T gates before running inverse cancellation hides adjacent and disjoint-wire commuting 3-qubit inverse pairs (the transpiler ordering issue fixed in `Qiskit/qiskit#17753`). `vericore::circuit` cancels adjacent and commuting self-inverse 1q, 2q, and 3q gates to a fixed point prior to 3-qubit unrolling and verifies truth-table equivalence with 64-state bit-sliced evaluation.

## Proof-Carrying Domain Registry and Unified Repositories

`vericore` unifies 11 standalone verification repositories and harnesses alongside the reversible quantum circuit pass modeled after `Qiskit/qiskit#17753`.

| Domain | Umbrella Module | Rust Crate | Lean 4 Namespaces | Unified Source Repositories |
| :--- | :--- | :--- | :--- | :--- |
| `crypto` | `vericore::crypto` | `vericore-crypto` | `LibcruxVerify` | `libcrux-lean4-verify` |
| `gpu-alloc` | `vericore::gpu_alloc` | `vericore-gpu-alloc` | `GpuSuballocVerify` | `gpu-suballoc-lean4` |
| `virtio` | `vericore::virtio` | `vericore-virtio` | `L4VirtioVerify` | `l4virtio-ring-lean4` |
| `prob` | `vericore::prob` | `vericore-prob` | `ProbConsistencyGuard` | `prob-consistency-guard` |
| `storage` | `vericore::storage` | `vericore-storage` | `ClawVMVerify`, `StenoAudit` | `clawvm-lean4-audit`, `steno-lean4-audit` |
| `sql` | `vericore::sql` | `vericore-sql` | `SqlRewriteGuard` | `lean4-sql-rewrite-guard`, `sql-rewrite-scorecard` |
| `automata` | `vericore::automata` | `vericore-automata` | `Finitum` | `Scientia-finita`, `Scientia-finita/proofs`, `Scientia-finita/automata` |
| `circuit` | `vericore::circuit` | `vericore-circuit` | `CircuitVerify` | `Qiskit/qiskit#17753` (native `vericore` domain) |

### Consolidated Repository Index (11 Unified Repositories)

1. `libcrux-lean4-verify`: Constant-time integer selection, slice zero verification, and ML-KEM (`q = 3329`) modular reduction bounds.
2. `gpu-suballoc-lean4`: Vulkan free-list allocator alignment, byte conservation, coalescing, and `bufferImageGranularity` page-conflict proofs.
3. `l4virtio-ring-lean4`: Split-virtqueue ring arithmetic, bounded descriptor-chain walking, and guest-to-host DMA region isolation.
4. `prob-consistency-guard`: Constructive rational arithmetic and modular Frechet-Boole probabilistic constraint propagation.
5. `clawvm-lean4-audit`: Lifecycle-aware 3-phase transactional writeback OCC invariants and Phase-2 frontier representation selection.
6. `steno-lean4-audit`: Distributed saga node event-log replay, unwinding monotonicity, and DAG parent recovery validation.
7. `lean4-sql-rewrite-guard`: Constructive Kleene three-valued SQL `NOT IN` vs `NOT EXISTS` rewrite soundness and RLS tenant isolation.
8. `sql-rewrite-scorecard`: Nullable relational algebra rewrite rules and Kleene operator laws.
9. `Scientia-finita`: Finite causal dynamics, discrete conservation laws, and reproducible verification manifests.
10. `Scientia-finita/proofs`: Constructive Lean 4 proofs for cellular automata light cones, reversible bijections, and Landauer bit erasure.
11. `Scientia-finita/automata`: Safe 64-cells-per-word SWAR cellular automata, Margolus HPP lattice gas, and zero-dependency SHA-256.

## Performance and Constructive Safety Policy

With `[profile.release]` (`opt-level = 3`, `lto = "thin"`, `codegen-units = 1`), the entire 361,869-check runtime differential self-test suite across all eight domains completes in roughly `3.1 ms` natively (`~16.5 ms` inside WebAssembly) on a single thread:

| Domain | Differential Checks | Typical Release Time | What Runs Live |
| :--- | ---: | ---: | :--- |
| `crypto` | 263,424 | ~0.44 ms | All 65,536 `i16` Barrett and Montgomery reductions + 256 constant-time selector sweeps |
| `gpu-alloc` | 2,939 | ~1.18 ms | 2,000-op Vulkan `bufferImageGranularity` churn + full drain to 1 coalesced block |
| `virtio` | 1,500 | ~0.17 ms | 1,500 adversarial ring wraparound, cyclic descriptor chain, and `u64::MAX` DMA trials |
| `prob` | 513 | ~0.18 ms | 128 exact `i128` rational joint distributions + modular contradiction witness |
| `storage` | 9,386 | ~0.05 ms | `ClawVM` 3-phase OCC batch + exhaustive 9,331 `Steno` saga traces and 49 DAG pairs |
| `sql` | 170 | < 0.01 ms | Nullable `NOT IN` counterexample, exhaustive `NOT NULL` equivalence, and 3VL RLS checks |
| `automata` | 67,553 | ~0.87 ms | Rule 30 light cone, 1D and 2D time reversal, 65,536-state 4x4 torus Landauer audit, SHA-256 |
| `circuit` | 16,384 | ~0.20 ms | 64 random 8-qubit Toffoli/Fredkin circuits bit-sliced across all 256 basis states |
| **Total** | **361,869** | **~3.09 ms** | **8/8 proof-carrying domains verified** |

Both the Lean proof kernel and the Rust workspace enforce mechanical gates in continuous integration:

- **Constructive Lean 4 kernel (`0 sorryAx`, `0 Classical.choice`)**: Every exported theorem is audited by `lake env lean Vericore/AxiomCheck.lean`. Continuous integration rejects any proof trace containing `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.
- **Memory-safe zero-dependency Rust (`unsafe_code = "forbid"`)**: All eleven workspace crates inherit `[workspace.lints.rust] unsafe_code = "forbid"` in `Cargo.toml` and compile without external `crates.io` packages, keeping `Cargo.lock` free of third-party dependencies.
- **Lexical and cryptographic attestation**: `vericore certify` lexically scans every `.lean` and `.rs` source file, verifies zero `sorry` placeholders and zero `unsafe` keyword tokens, runs all eight differential domain self-tests, and hashes every file into a deterministic SHA-256 Merkle certificate using `vericore_automata::sha256`.

## Build, Verify, Certify, and Serve the Web Studio

### 1. Build and Audit the Lean 4.36.0 Proofs

```bash
cd lean
lake build
lake env lean Vericore/AxiomCheck.lean
```

### 2. Format, Lint, and Test the Rust Workspace (Including Doc-Tests)

```bash
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
```

### 3. Build and Preview the Static WebAssembly Browser Studio

```bash
rustup target add wasm32-unknown-unknown
python3 scripts/build_web.py
python3 -m http.server 8080 --directory web/dist
```

### 4. CLI Reference (`vericore`)

```bash
# Live side-by-side Naive-vs-VeriCore demonstrations (table or JSON)
cargo run -p vericore-cli -- demo
cargo run -p vericore-cli -- demo gpu-alloc --format json

# Plain-English bug, Lean theorem, and 5-line Rust usage guides (Markdown or JSON)
cargo run -p vericore-cli -- explain
cargo run -p vericore-cli -- explain virtio
cargo run -p vericore-cli -- explain circuit --format json

# Domain registry and deterministic runtime differential self-tests
cargo run -p vericore-cli -- list-domains
cargo run -p vericore-cli -- self-test

# Deterministic Proof-Carrying Verification Certificate (JSON, Markdown, or SARIF 2.1.0)
cargo run -p vericore-cli -- certify --lean-dir lean --format markdown
cargo run -p vericore-cli -- certify --lean-dir lean --format json --output vericore-cert.json
cargo run -p vericore-cli -- certify --lean-dir lean --format sarif --output vericore.sarif
```

## License

MIT License. See [LICENSE](LICENSE) for details.
