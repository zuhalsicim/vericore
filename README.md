# VeriCore

[![CI](https://github.com/zuhalsicim/vericore/actions/workflows/ci.yml/badge.svg)](https://github.com/zuhalsicim/vericore/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0_(436_theorems%2C_0_sorry)-blue.svg)](lean/)
[![Rust](https://img.shields.io/badge/Rust-forbid(unsafe__code)%2C_0_deps-orange.svg)](crates/)
[![License: MIT](https://img.shields.io/badge/License-MIT-slate.svg)](LICENSE)

`vericore` is a proof-carrying systems verification suite pairing constructive Lean 4.36.0 proofs (`lean/`, 436 exported theorems across 479 total theorems with zero `sorryAx` and zero `Classical.choice`) with a 9-crate safe Rust workspace (`crates/`). Every Rust crate builds exclusively on the Rust standard library (`std` and `core`) with zero external `crates.io` dependencies and workspace-level `unsafe_code = "forbid"` enforcement.

The project consolidates formal invariants, counterexample witnesses, and deterministic differential engines across eight systems and scientific computing domains: constant-time cryptography, Vulkan GPU memory sub-allocation, split-virtqueue DMA isolation, exact rational probability propagation, transactional storage and distributed saga recovery, SQL three-valued query rewrite gates, reversible cellular automata and Landauer thermodynamics, and quantum circuit inverse cancellation.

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

    subgraph Rust["Zero-Dependency Safe Rust Workspace (crates/)"]
        R1["vericore-crypto"]
        R2["vericore-gpu-alloc"]
        R3["vericore-virtio"]
        R4["vericore-prob"]
        R5["vericore-storage"]
        R6["vericore-sql"]
        R7["vericore-automata (SWAR + FIPS 180-4 SHA-256)"]
        R8["vericore-circuit"]
        CLI["vericore-cli (list-domains, self-test, certify)"]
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
```

## Proof-Carrying Domains and Unified Repositories

`vericore` unifies 11 standalone verification repositories and harnesses alongside the reversible quantum circuit pass modeled after `Qiskit/qiskit#17753`.

| Domain | Rust Crate | Lean 4 Namespaces | Core Verified Mechanism | Unified Source Repositories |
| :--- | :--- | :--- | :--- | :--- |
| `crypto` | `vericore-crypto` | `LibcruxVerify` | Branchless constant-time masks, selection, conditional swap, generic slice zero checks, and ML-KEM (`q = 3329`) Barrett and Montgomery reduction across all 65,536 `i16` inputs | `libcrux-lean4-verify` |
| `gpu-alloc` | `vericore-gpu-alloc` | `GpuSuballocVerify` | Sorted free-list GPU memory sub-allocator enforcing checked alignment, pairwise disjointness, Vulkan `bufferImageGranularity` page separation, and single-block coalescing upon full drain | `gpu-suballoc-lean4` |
| `virtio` | `vericore-virtio` | `L4VirtioVerify` | `L4virtio` split-virtqueue 16-bit wrapping ring indices, fuel-bounded descriptor-chain cycle and out-of-bounds detector, and overflow-safe guest physical DMA slice containment | `l4virtio-ring-lean4` |
| `prob` | `vericore-prob` | `ProbConsistencyGuard` | Exact 128-bit GCD-normalized rational numbers, Frechet-Boole conjunction, disjunction, complement, and conditional bounds, and modular joint probability conflict witnesses | `prob-consistency-guard` |
| `storage` | `vericore-storage` | `ClawVMVerify`, `StenoAudit` | `ClawVM` 3-phase optimistic concurrency writeback state machine, selective dirty-bit preservation, Phase-2 frontier dirty-block selector, and `Steno` distributed saga log replay | `clawvm-lean4-audit`, `steno-lean4-audit` |
| `sql` | `vericore-sql` | `SqlRewriteGuard` | SQL Kleene three-valued logic (`True`, `False`, `Unknown`), `IS DISTINCT FROM`, `COALESCE`, schema-gated `NOT IN` to `NOT EXISTS` rewrite soundness, and PostgreSQL RLS conjunction non-interference | `lean4-sql-rewrite-guard`, `sql-rewrite-scorecard` |
| `automata` | `vericore-automata` | `Finitum` | 64-bit word-packed Rule 30 and Rule 110 cellular automata, exact bit-for-bit time-reversible second-order and HPP Margolus lattice-gas dynamics, Landauer erasure energy bounds, and FIPS 180-4 SHA-256 | `Scientia-finita`, `Scientia-finita/proofs`, `Scientia-finita/automata` |
| `circuit` | `vericore-circuit` | `CircuitVerify` | Reversible and quantum computational-basis circuit pass cancelling adjacent and disjoint-wire commuting self-inverse 1q, 2q, and 3q (`X`, `CX`, `SWAP`, `CCX`, `CSWAP`) gates prior to 3-qubit unrolling | `Qiskit/qiskit#17753` (native `vericore` domain) |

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

## Constructive Axiom and Safety Policy

Both the proof kernel and the runtime workspace enforce strict mechanical gates in continuous integration:

- **Constructive Lean 4 kernel (`0 sorryAx`, `0 Classical.choice`)**: Every exported theorem is audited by `lake env lean Vericore/AxiomCheck.lean`. Continuous integration rejects any proof trace containing `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.
- **Memory-safe zero-dependency Rust (`unsafe_code = "forbid"`)**: All nine workspace crates inherit `[workspace.lints.rust] unsafe_code = "forbid"` in `Cargo.toml` and compile without external `crates.io` packages, keeping clean builds fast and eliminating third-party supply-chain dependencies.
- **Lexical and cryptographic attestation**: `vericore certify` lexically scans every `.lean` and `.rs` source file, verifies zero `sorry` placeholders and zero `unsafe` keyword tokens, runs all eight differential domain self-tests, and hashes every file into a deterministic SHA-256 Merkle certificate using `vericore_automata::sha256`.

## Quickstart

### 1. Build and Audit the Lean 4.36.0 Proofs

```bash
cd lean
lake build
lake env lean Vericore/AxiomCheck.lean
```

### 2. Build, Lint, and Test the Rust Workspace

```bash
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
```

## CLI Usage (`vericore`)

List all eight proof-carrying domains, their Rust crates, Lean 4 proof namespaces, and unified source repositories:

```bash
cargo run -p vericore-cli -- list-domains
cargo run -p vericore-cli -- list-domains --format json
```

Execute the deterministic runtime differential invariant checks across all eight Rust crates:

```bash
cargo run -p vericore-cli -- self-test
cargo run -p vericore-cli -- self-test --format json
```

Generate a deterministic Proof-Carrying Verification Certificate in JSON, Markdown, or SARIF 2.1.0 format:

```bash
cargo run -p vericore-cli -- certify --lean-dir lean --format markdown
cargo run -p vericore-cli -- certify --lean-dir lean --format json --output vericore-cert.json
cargo run -p vericore-cli -- certify --lean-dir lean --format sarif --output vericore.sarif
```

## License

MIT License. See [LICENSE](LICENSE) for details.
