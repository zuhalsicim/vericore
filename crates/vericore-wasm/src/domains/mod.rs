// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Focused per-domain WebAssembly and C11/C++20 JSON RPC handlers and differential self-tests.

pub mod automata;
pub mod circuit;
pub mod cps;
pub mod crypto;
pub mod gpu_alloc;
pub mod ifc;
pub mod pipeline;
pub mod prob;
pub mod sql;
pub mod storage;
pub mod virtio;

pub(crate) struct DomainCheck {
    pub(crate) domain: &'static str,
    pub(crate) rule_id: &'static str,
    pub(crate) rust_crate: &'static str,
    pub(crate) passed: bool,
    pub(crate) checks: usize,
    pub(crate) detail: String,
}
