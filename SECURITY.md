# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `1.2.x` | Yes |
| `< 1.2.0` | No |

## Security and Verification Scope

VeriCore provides constructive Lean 4.36.0 proofs, `#![forbid(unsafe_code)]` zero-dependency Rust kernels, an exploit-aware Lean/Rust source certifier (`vericore certify`), and a pointer-free C11/C++20/WebAssembly byte-buffer ABI. We treat any of the following as security-relevant defects:

- A discrepancy where a Rust kernel in `crates/vericore-*` accepts an input violated by its paired Lean 4 invariant or panics on untrusted external input when returning a `Result` or boolean guard is documented.
- A comment, string, attribute, or encoding bypass that allows `sorry`, `native_decide`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `@[extern]`, `@[implemented_by]`, `@[csimp]`, user `axiom` declarations, or Rust `unsafe` blocks to evade `vericore certify` (`VC001` through `VC004`).
- An integer wraparound, buffer bounds error, or archive path/symlink escape bypass in `vericore-virtio`, `vericore-gpu-alloc`, `vericore-ifc`, `vericore-crypto`, or `vericore-wasm`.
- A CI or release workflow vulnerability affecting artifact integrity or SLSA build provenance attestations.

Please review the **Scope and Limits** section in `README.md` for effects explicitly outside the discrete model (such as silicon multiplier timing, OS filesystem TOCTOU races without `O_NOFOLLOW`, and unverified LLVM/WASM code generation).

## Reporting a Vulnerability

Please do **not** open a public GitHub issue for suspected security or soundness vulnerabilities.

Report vulnerabilities privately through one of two channels:

1. **GitHub Private Vulnerability Reporting (preferred):** [https://github.com/zuhalsicim/vericore/security/advisories/new](https://github.com/zuhalsicim/vericore/security/advisories/new)
2. **Direct email:** `sicimzuhal@gmail.com` with the subject line `[SECURITY] vericore: <short summary>`.

Include a minimal reproduction input (such as a Rust test case, `vericore invoke` payload, or `.lean` snippet) and the expected vs actual behavior.

## Response Timeline

- **Initial acknowledgment:** within 48 hours.
- **Triage and reproduction assessment:** within 5 days.
- **Fix and coordinated release:** patched release with regression tests, updated SARIF rules if applicable, and credit in release notes (unless anonymity is requested).
