// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Machine-readable JSON RPC subcommand (`vericore invoke`) sharing the exact protocol
//! exposed by `include/vericore.h` and `vericore_wasm.wasm`.

/// Execute a newline-delimited VeriCore JSON RPC payload (or read from `stdin` when `None`).
pub fn execute_invoke(payload: Option<String>) -> Result<String, String> {
    let raw = match payload {
        Some(p) => p,
        None => {
            use std::io::Read as _;
            let mut buf = String::new();
            std::io::stdin()
                .read_to_string(&mut buf)
                .map_err(|e| format!("failed to read invoke payload from stdin: {e}"))?;
            buf
        }
    };
    let mut resp = vericore_wasm::invoke_command(&raw);
    if !resp.ends_with('\n') {
        resp.push('\n');
    }
    if resp.contains("\"ok\":true") {
        Ok(resp)
    } else {
        Err(resp)
    }
}
