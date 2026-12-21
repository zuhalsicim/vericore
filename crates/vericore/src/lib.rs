// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Single-dependency safe Rust umbrella crate for `vericore`.
//!
//! Re-exports all ten zero-dependency systems and scientific computing verification
//! crates backed by constructive Lean 4.36.0 proofs (`0 sorryAx`, `0 Classical.choice`).
//!
//! # Quickstart
//!
//! ```
//! use vericore::gpu_alloc::{ResourceKind, SubAllocator};
//! use vericore::sql::{check_not_in_to_not_exists_soundness, sql_not_in, Val3};
//!
//! let mut gpu = SubAllocator::new(65_536, 4096).unwrap();
//! let buf = gpu.alloc(256, 256, ResourceKind::Linear).unwrap();
//! let img = gpu.alloc(256, 256, ResourceKind::Optimal).unwrap();
//! assert_eq!((buf.offset, img.offset), (0, 4096));
//!
//! assert!(!check_not_in_to_not_exists_soundness(false, true));
//! assert_eq!(sql_not_in(Some(1), &[Some(2), None]), Val3::Unknown);
//! ```

/// Constant-time secret masks, selection, conditional swap, zero-slice checks, and
/// ML-KEM (`q = 3329`) Barrett and Montgomery reduction (`LibcruxVerify`).
///
/// ```
/// use vericore::crypto::{barrett_reduce, ct_is_all_zero_slice, ct_select_u64};
///
/// assert_eq!(ct_is_all_zero_slice(&[0u8; 32]), 1);
/// assert_eq!(ct_is_all_zero_slice(&[0u8, 1, 0]), 0);
/// assert_eq!(ct_select_u64(0xAAAA, 0x5555, 0), 0xAAAA);
/// assert_eq!(barrett_reduce(32_000), -1290);
/// ```
pub use vericore_crypto as crypto;

/// Vulkan sorted free-list GPU memory sub-allocator with `bufferImageGranularity`
/// page isolation and single-block drain coalescing (`GpuSuballocVerify`).
///
/// ```
/// use vericore::gpu_alloc::{ResourceKind, SubAllocator};
///
/// let mut sub = SubAllocator::new(65_536, 4096).unwrap();
/// let buf = sub.alloc(100, 16, ResourceKind::Linear).unwrap();
/// let img = sub.alloc(128, 64, ResourceKind::Optimal).unwrap();
/// assert_eq!((buf.offset, img.offset), (0, 4096));
/// sub.free(buf.handle).unwrap();
/// sub.free(img.handle).unwrap();
/// assert_eq!(sub.free_block_count(), 1);
/// ```
pub use vericore_gpu_alloc as gpu_alloc;

/// Split-virtqueue 16-bit wrapping ring indices, fuel-bounded descriptor-chain cycle
/// detection, and overflow-safe guest-to-host DMA translation (`L4VirtioVerify`).
///
/// ```
/// use vericore::virtio::{ChainError, DescFlags, Descriptor, DmaRegion, walk_descriptor_chain};
///
/// let region = DmaRegion::new(0x10_0000, 0x80_0000, 4096, false).unwrap();
/// assert!(!region.contains_slice(u64::MAX - 15, 64));
/// let cyclic = [Descriptor { addr: 0x10_0000, len: 64, flags: DescFlags::from_raw(1), next: 0 }; 4];
/// assert_eq!(walk_descriptor_chain(&cyclic, 0), Err(ChainError::CycleDetected));
/// ```
pub use vericore_virtio as virtio;

/// Exact 128-bit GCD-normalized rational numbers, Frechet-Boole probability interval
/// bounds, and modular joint consistency propagation (`ProbConsistencyGuard`).
///
/// ```
/// use vericore::prob::{frechet_conjunction, ProbInterval, Rational};
///
/// let p_a = ProbInterval::new(Rational::parse("0.85").unwrap(), Rational::ONE).unwrap();
/// let p_b = ProbInterval::new(Rational::parse("0.85").unwrap(), Rational::ONE).unwrap();
/// let joint = frechet_conjunction(p_a, p_b).unwrap();
/// assert_eq!(joint.lo(), Rational::parse("0.70").unwrap());
/// ```
pub use vericore_prob as prob;

/// `ClawVM` 3-phase transactional OCC writeback with selective dirty-bit preservation
/// and `Steno` distributed saga event-log replay (`ClawVMVerify`, `StenoAudit`).
///
/// ```
/// use vericore::storage::{
///     commit_batch_safe, stage_entry, JournalState, WritebackEntry, WritebackOp, WritebackStatus,
/// };
///
/// let mut journal = JournalState::new();
/// journal.set_committed_version(0, 1);
/// let e1 = stage_entry(&mut journal, WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10));
/// let e2 = stage_entry(&mut journal, WritebackEntry::new_staged(2, 0, WritebackOp::SetWithVersion, 1, 11));
/// let out = commit_batch_safe(&mut journal, &[e1, e2]);
/// assert_eq!((out[0].entry.status, out[1].entry.status), (WritebackStatus::Committed, WritebackStatus::Rejected));
/// assert!(!journal.is_dirty(10) && journal.is_dirty(11));
/// ```
pub use vericore_storage as storage;

/// SQL Kleene three-valued logic, schema-gated `NOT IN` to `NOT EXISTS` rewrite
/// soundness checks, and PostgreSQL RLS conjunction guards (`SqlRewriteGuard`).
///
/// ```
/// use vericore::sql::{
///     check_not_in_to_not_exists_soundness, enforce_rls_conjunction, sql_not_in, TenantRow, Val3,
/// };
///
/// assert!(!check_not_in_to_not_exists_soundness(false, true));
/// assert_eq!(sql_not_in(Some(1), &[Some(2), None]), Val3::Unknown);
/// let rows = [TenantRow { row_id: 1, tenant_id: 7, payload: 10 }, TenantRow { row_id: 2, tenant_id: 8, payload: 20 }];
/// let visible = enforce_rls_conjunction(7, &rows, |_| Val3::True);
/// assert_eq!(visible.len(), 1);
/// ```
pub use vericore_sql as sql;

/// 64-cells-per-word SWAR cellular automata, exact time-reversible 2D Margolus HPP
/// lattice gas, Landauer bit-erasure energy bounds, and FIPS 180-4 SHA-256 (`Finitum`).
///
/// ```
/// use vericore::automata::{HppGas, landauer_erasure_bound_joules, DEFAULT_TEMPERATURE_K};
///
/// let initial = HppGas::chamber_expansion(16, 16, 0x2026);
/// let mut gas = initial.clone();
/// gas.evolve_forward(20);
/// gas.evolve_backward(20);
/// assert_eq!(gas.hamming_distance(&initial), 0);
/// assert!(landauer_erasure_bound_joules(1.0, DEFAULT_TEMPERATURE_K) > 2.8e-21);
/// ```
pub use vericore_automata as automata;

/// Reversible and quantum computational-basis circuit optimizer cancelling adjacent
/// and disjoint-wire commuting 1q/2q/3q self-inverse gates (`CircuitVerify`).
///
/// ```
/// use vericore::circuit::{cancel_self_inverse_pass, circuits_truth_table_equivalent, Gate};
///
/// let raw = [Gate::Ccx(0, 1, 2), Gate::X(4), Gate::Ccx(1, 0, 2)];
/// let opt = cancel_self_inverse_pass(&raw);
/// assert_eq!(opt, vec![Gate::X(4)]);
/// assert!(circuits_truth_table_equivalent(&raw, &opt, 6));
/// ```
pub use vericore_circuit as circuit;

/// Multi-agent MCP information-flow control, monotone capability attenuation, and
/// archive path/symlink escape hardening (`DelegatedMcpIfc`).
///
/// ```
/// use vericore::ifc::{
///     standard_mcp_policy, validate_archive_entry_path, ArchivePathError, Cap, CapSet, ConfLabel,
///     DeniedReason, Event, HumanResponse, MonitorState, ToolCall, Verdict,
/// };
///
/// let policy = standard_mcp_policy();
/// let mut mon = MonitorState::init(0, ConfLabel::Secret, false, CapSet::of_cap(Cap::OpenIssue));
/// let leak = Event::ToolCall {
///     session_id: 0,
///     call: ToolCall::new("github", "open_issue", "public/leak"),
/// };
/// assert_eq!(mon.step(&policy, &leak, HumanResponse::Approve), Verdict::Denied(DeniedReason::LatticeViolation));
/// assert_eq!(validate_archive_entry_path("sub/link", Some("../../etc/passwd")), Err(ArchivePathError::SymlinkTargetEscapesRoot));
/// ```
pub use vericore_ifc as ifc;

/// Exact 128-bit rational division-only $L D L^T$ Sum-of-Squares Gram matrix verifier and
/// Whitney peg-insertion contact-jamming safety shield (`LyapunovLean4`, `CadPegSafety`).
///
/// ```
/// use vericore::cps::{check_whitney_jamming_margin, parse_gram_matrix, verify_psd_ldlt, LdltOutcome, QRat};
///
/// let false_psd = parse_gram_matrix("1, 1; 1, 999999/1000000").unwrap();
/// assert!(matches!(verify_psd_ldlt(&false_psd).unwrap(), LdltOutcome::Refuted { .. }));
/// let jam = check_whitney_jamming_margin(QRat::parse("1/5").unwrap(), QRat::from_int(10), QRat::from_int(5), QRat::from_int(2), QRat::from_int(6)).unwrap();
/// assert!(jam.no_jamming);
/// ```
pub use vericore_cps as cps;
