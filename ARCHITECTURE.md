# VeriCore Architecture

VeriCore separates mathematical specification, runtime execution, and foreign-function transport into three auditable layers with zero third-party runtime dependencies.

```mermaid
flowchart LR
    subgraph Lean["Lean 4.36.0 Proof Kernel (lean/)"]
        L1["13 Proof Libraries (861 Public Theorems)"]
        L2["Vericore/AxiomCheck.lean (#print axioms)"]
    end

    subgraph Rust["Safe Rust Workspace (crates/, 0 External Crates)"]
        R1["10 Domain Crates (#![forbid(unsafe_code)])"]
        R2["vericore Umbrella Crate"]
        R3["vericore-cli (certify, self-test, demo, invoke, SARIF 2.1.0)"]
        R4["vericore-wasm (JSON RPC + Scalar C-ABI Kernels)"]
    end

    subgraph Targets["Zero-Unsafe Host & Browser Surfaces"]
        T1["C11 / C++20 Shared Library (include/vericore.h)"]
        T2["Python ctypes Bridge (examples/python_ctypes_bridge.py)"]
        T3["WebAssembly Studio (web/ ES Modules + vericore_wasm.wasm)"]
    end

    L1 --> L2
    L1 -. "Mirrored discrete invariants & 363,113 checks" .-> R1
    R1 --> R2
    R1 --> R3
    R1 --> R4
    R4 --> T1
    T1 --> T2
    R4 --> T3
```

## 1. Repository and Crate Map

| Layer | Path | Responsibility |
| :--- | :--- | :--- |
| Constructive proofs | `lean/` | 13 Lean 4.36.0 proof libraries (`LibcruxVerify`, `GpuSuballocVerify`, `L4VirtioVerify`, `ProbConsistencyGuard`, `ClawVMVerify`, `StenoAudit`, `SqlRewriteGuard`, `Finitum`, `CompositionalGridSynth`, `CircuitVerify`, `DelegatedMcpIfc`, `LyapunovLean4`, `CadPegSafety`) plus `Vericore/AxiomCheck.lean`. |
| Domain kernels | `crates/vericore-{crypto,gpu-alloc,virtio,prob,storage,sql,automata,circuit,ifc,cps}` | Ten standalone `#![forbid(unsafe_code)]` Rust libraries using only `core` and `std`. Every module is kept under 500 lines for direct auditability. |
| Umbrella crate | `crates/vericore` | Single Rust dependency re-exporting all 10 domain crates, paired with workspace integration tests (`tests/`), runnable examples (`examples/`), and `benchmarks/bench_kernels.rs`. |
| CLI and certifier | `crates/vericore-cli` | `vericore` binary implementing `certify`, `self-test`, `demo`, `explain`, `invoke`, and `list-domains`, plus deterministic SARIF 2.1.0 emission with a SHA-256 Merkle provenance digest. |
| C11/C++20 and WASM ABI | `crates/vericore-wasm`, `include/vericore.h` | Pointer-free thread-local byte-buffer JSON RPC and scalar C-ABI fast paths compiled to `.so`, `.dylib`, `.dll`, and `wasm32-unknown-unknown`. |
| Browser studio | `web/` | Static ES module playground (`web/app.js`, `web/js/*.js`, `web/css/*.css`) executing `vericore_wasm.wasm` locally in the browser and deep-linking into `physdeck` and `invaria`. |

## 2. How `vericore certify` Catches Proof and Memory Bypasses

Running `lake build` alone confirms that Lean files type-check, but a Lean module can still introduce axioms or compiler-trusted overrides if nobody audits the source tokens and axiom traces. VeriCore closes that gap with two independent gates:

1. **Kernel axiom trace gate (`lean/Vericore/AxiomCheck.lean`):** Imports all 13 proof libraries and runs `#print axioms` on every exported theorem. CI rejects the build if any theorem depends on `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.
2. **Comment-aware source scanner (`crates/vericore-cli/src/certify.rs` and `rust_scan.rs`):**
   - For `.lean` files, `strip_lean_comments_and_strings` strips `--` line comments, arbitrarily nested `/- ... -/` block comments, and escaped `"..."` string literals while preserving line structure. The scanner then checks four rules:
     - `VC002` (`LeanZeroSorry`): rejects any standalone `sorry` identifier token.
     - `VC003` (`LeanZeroKernelBypass`): rejects `@[extern]`, `@[implemented_by]`, `@[csimp]`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and `Classical.choice`.
     - `VC004` (`LeanZeroUserAxioms`): rejects any user-declared `axiom` keyword token.
   - For `.rs` files, `count_forbidden_rust_tokens` strips `//` line comments, nested `/* ... */` block comments, normal and raw string literals (`r#"..."#`), character literals, and lifetime tokens (`'a`) before verifying `VC001` (`RustForbidUnsafe`): zero `unsafe` keyword tokens anywhere under `crates/`.

All findings, per-domain self-test counts, and file digests are folded into a deterministic FIPS 180-4 SHA-256 Merkle root and emitted as SARIF 2.1.0 (`vericore-certificate.sarif`).

## 3. Zero-Unsafe C11/C++20 and WebAssembly FFI

Rust marks `#[no_mangle]` as an unsafe attribute under `#![forbid(unsafe_code)]` because unmangled global linker symbols can collide across foreign libraries. To keep `0` `unsafe` tokens across all 13 Rust crates while still exporting stable C11 and WebAssembly symbols:

1. `crates/vericore-wasm/src/ffi.rs` defines 13 pointer-free `pub extern "C" fn` entrypoints (4 `vericore_wasm_*` byte-buffer routines, 4 `vericore_ffi_*` byte-buffer aliases, and 5 scalar fast-path guards) rooted in `#[used] static WASM_FFI_ROOTS`.
2. All variable-length RPC payloads cross the boundary one `u8` at a time through thread-local `Vec<u8>` input/output buffers, eliminating raw pointer dereferences on the Rust side.
3. `scripts/build_cdylib.py` compiles `vericore-wasm` with `-C symbol-mangling-version=v0` and maps the deterministic Rust v0 symbols to the exact 13 C names declared in `include/vericore.h` using `/DEF:` on Windows MSVC, `-Wl,-alias` on macOS ld64, and `staticlib` + `objcopy --globalize-symbol` + a generated C11 visibility shim on Linux ELF.
4. `scripts/build_web.py` rewrites the WebAssembly export section of `vericore_wasm.wasm` so JavaScript callers invoke `vericore_wasm_*` and `vericore_ffi_*` directly.

## 4. Adding a New Verified Domain

1. **Prove the discrete model in Lean 4.36.0:** Create `lean/<DomainLib>/` and add the library target to `lean/lakefile.lean`. Prove all safety and soundness theorems constructively without `sorry`, `Classical.choice`, `native_decide`, or custom `axiom` declarations, and register the exported theorems in `lean/Vericore/AxiomCheck.lean`.
2. **Implement the zero-dependency Rust crate:** Create `crates/vericore-<domain>/` with `#![forbid(unsafe_code)]`, 2-line `Apache-2.0` SPDX headers, zero external dependencies, modules under 500 lines, and exhaustive or randomized differential unit tests.
3. **Wire the workspace surfaces:**
   - Re-export the crate in `crates/vericore/src/lib.rs` and add `crates/vericore/tests/<domain>.rs`.
   - Register the domain metadata, self-test, demo, explanation, and `invoke` handler in `crates/vericore-cli/src/`.
   - Add the JSON RPC handler in `crates/vericore-wasm/src/domains/<domain>.rs` and wire it into `crates/vericore-wasm/src/rpc.rs`.
   - Add catalog and interactive playground support in `web/js/`.
4. **Verify end-to-end:** Run `python3 scripts/check_spdx.py`, `lake build`, `cargo test --workspace`, `vericore certify`, `python3 scripts/build_cdylib.py`, `python3 scripts/test_examples.py`, and `python3 scripts/build_web.py`.
