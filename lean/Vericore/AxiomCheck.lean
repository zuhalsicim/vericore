-- Copyright 2026 Zuhal Karadavut
-- SPDX-License-Identifier: Apache-2.0

import LibcruxVerify
import GpuSuballocVerify
import L4VirtioVerify
import ProbConsistencyGuard
import ClawVMVerify
import StenoAudit
import SqlRewriteGuard
import Finitum
import CircuitVerify
import DelegatedMcpIfc
import CompositionalGridSynth
import LyapunovLean4
import CadPegSafety

/-
# Vericore Unified Constructive Axiom Gate

Prints the kernel axiom footprint of theorems across all 13 formal verification libraries in the
`Vericore` Lean 4.36.0 monorepo, verifying zero occurrences of `sorryAx`, `Classical.choice`,
`Lean.ofReduceBool`, or `Lean.trustCompiler`.
-/

-- ============================================================================
-- 1. LibcruxVerify (75 exported theorems: Secrets 46 + MlKemArithmetic 29)
-- ============================================================================
#print axioms LibcruxVerify.Secrets.getElem_allOnes_c
#print axioms LibcruxVerify.Secrets.getElem_not_c
#print axioms LibcruxVerify.Secrets.ctMask32_spec
#print axioms LibcruxVerify.Secrets.ctMask64_spec
#print axioms LibcruxVerify.Secrets.selectXor_zero
#print axioms LibcruxVerify.Secrets.selectXor_allOnes
#print axioms LibcruxVerify.Secrets.selectXor_spec
#print axioms LibcruxVerify.Secrets.selectOr_allOnes
#print axioms LibcruxVerify.Secrets.selectOr_zero
#print axioms LibcruxVerify.Secrets.selectOr_eq_selectXor
#print axioms LibcruxVerify.Secrets.select8_spec
#print axioms LibcruxVerify.Secrets.select16_spec
#print axioms LibcruxVerify.Secrets.select32_spec
#print axioms LibcruxVerify.Secrets.select64_spec
#print axioms LibcruxVerify.Secrets.cswapMask_allOnes
#print axioms LibcruxVerify.Secrets.cswapMask_zero
#print axioms LibcruxVerify.Secrets.cswapMask_involutive
#print axioms LibcruxVerify.Secrets.cswapMask_preserves_xor
#print axioms LibcruxVerify.Secrets.cswapMask_preserves_values
#print axioms LibcruxVerify.Secrets.cswap8_spec
#print axioms LibcruxVerify.Secrets.cswap16_spec
#print axioms LibcruxVerify.Secrets.cswap32_spec
#print axioms LibcruxVerify.Secrets.cswap64_spec
#print axioms LibcruxVerify.Secrets.cswap64_involutive
#print axioms LibcruxVerify.Secrets.isNonZeroBit_zero
#print axioms LibcruxVerify.Secrets.isNonZeroBit_ne_zero
#print axioms LibcruxVerify.Secrets.isAllZeroBit_spec
#print axioms LibcruxVerify.Secrets.isAllZeroBit_eq_one_iff
#print axioms LibcruxVerify.Secrets.isAllZeroBit_eq_zero_iff
#print axioms LibcruxVerify.Secrets.isAllZeroBit_edge_msb_lsb_8
#print axioms LibcruxVerify.Secrets.isAllZeroBit_edge_msb_lsb_16
#print axioms LibcruxVerify.Secrets.isAllZeroBit_edge_msb_lsb_32
#print axioms LibcruxVerify.Secrets.isAllZeroBit_edge_msb_lsb_64
#print axioms LibcruxVerify.Secrets.isAllZeroBit_edge_msb_only_8
#print axioms LibcruxVerify.Secrets.isAllZeroBit_edge_msb_only_16
#print axioms LibcruxVerify.Secrets.isAllZeroBit_edge_msb_only_32
#print axioms LibcruxVerify.Secrets.isAllZeroBit_edge_msb_only_64
#print axioms LibcruxVerify.Secrets.ctIsAllZeroU32_spec
#print axioms LibcruxVerify.Secrets.ctIsAllZeroU64_spec
#print axioms LibcruxVerify.Secrets.orFold_eq_zero_iff
#print axioms LibcruxVerify.Secrets.isAllZeroSlice_eq_one_iff
#print axioms LibcruxVerify.Secrets.isAllZeroSlice_empty
#print axioms LibcruxVerify.Secrets.isAllZeroSliceU8_eq_one_iff
#print axioms LibcruxVerify.Secrets.isAllZeroSliceU16_eq_one_iff
#print axioms LibcruxVerify.Secrets.isAllZeroSliceU32_eq_one_iff
#print axioms LibcruxVerify.Secrets.isAllZeroSliceU64_eq_one_iff

#print axioms LibcruxVerify.MlKemArithmetic.montgomery_inv_identities
#print axioms LibcruxVerify.MlKemArithmetic.signedMod16_isI16
#print axioms LibcruxVerify.MlKemArithmetic.signedMod16_mod_eq
#print axioms LibcruxVerify.MlKemArithmetic.signedMod16_eq_self
#print axioms LibcruxVerify.MlKemArithmetic.barrettT_panic_free
#print axioms LibcruxVerify.MlKemArithmetic.barrettQuotient_bounds_all_i16
#print axioms LibcruxVerify.MlKemArithmetic.barrettQuotient_mul_Q_panic_free_iff
#print axioms LibcruxVerify.MlKemArithmetic.barrett_upstream_precond_panic_free
#print axioms LibcruxVerify.MlKemArithmetic.barrettReduceElement_congruent
#print axioms LibcruxVerify.MlKemArithmetic.barrettReduceElement_tight_bounds
#print axioms LibcruxVerify.MlKemArithmetic.barrettReduceElement_bounds_sharp
#print axioms LibcruxVerify.MlKemArithmetic.barrettReduceElementBV_toInt_eq
#print axioms LibcruxVerify.MlKemArithmetic.montK_panic_free
#print axioms LibcruxVerify.MlKemArithmetic.montKTimesQ_panic_free
#print axioms LibcruxVerify.MlKemArithmetic.montC_bounds
#print axioms LibcruxVerify.MlKemArithmetic.montgomeryReduceElement_exact_identity
#print axioms LibcruxVerify.MlKemArithmetic.montgomeryReduceElement_congruent
#print axioms LibcruxVerify.MlKemArithmetic.montgomeryReduceElement_congruent_inv
#print axioms LibcruxVerify.MlKemArithmetic.montgomeryReduceElement_tight_bounds_general
#print axioms LibcruxVerify.MlKemArithmetic.montgomeryReduceElement_bounds_general_sharp
#print axioms LibcruxVerify.MlKemArithmetic.montgomeryReduceElement_tight_bounds_half
#print axioms LibcruxVerify.MlKemArithmetic.montgomeryMultiplyFeByFer_spec
#print axioms LibcruxVerify.MlKemArithmetic.condSubtract3329_branchless_eq
#print axioms LibcruxVerify.MlKemArithmetic.condSubtract3329_canonical
#print axioms LibcruxVerify.MlKemArithmetic.toUnsignedRep_branchless_eq
#print axioms LibcruxVerify.MlKemArithmetic.toUnsignedRep_panic_free
#print axioms LibcruxVerify.MlKemArithmetic.toUnsignedRep_canonical
#print axioms LibcruxVerify.MlKemArithmetic.barrett_then_toUnsignedRep_canonical
#print axioms LibcruxVerify.MlKemArithmetic.montgomeryMul_then_toUnsignedRep_canonical

-- ============================================================================
-- 2. GpuSuballocVerify (57 exported theorems: Alignment 14 + Granularity 11 + FreeList 32)
-- ============================================================================
#print axioms GpuSuballocVerify.isPow2_pos
#print axioms GpuSuballocVerify.pow2_le_pow2_iff
#print axioms GpuSuballocVerify.isPow2_dvd_of_le
#print axioms GpuSuballocVerify.alignDown_le
#print axioms GpuSuballocVerify.alignDown_mod_zero
#print axioms GpuSuballocVerify.alignUp_ge
#print axioms GpuSuballocVerify.alignUp_mod_zero
#print axioms GpuSuballocVerify.alignUp_padding_lt
#print axioms GpuSuballocVerify.alignUp_eq_self_of_mod_zero
#print axioms GpuSuballocVerify.alignUp_idempotent
#print axioms GpuSuballocVerify.alignUp_mono
#print axioms GpuSuballocVerify.alignUp_minimal
#print axioms GpuSuballocVerify.alignUp_gt_of_mod_pos
#print axioms GpuSuballocVerify.alignUp_preserves_dvd

#print axioms GpuSuballocVerify.hasGranularityConflict_symm
#print axioms GpuSuballocVerify.hasGranularityConflict_self
#print axioms GpuSuballocVerify.pageIndex_eq_iff_alignDown_eq
#print axioms GpuSuballocVerify.mod_pos_of_lt_and_same_page
#print axioms GpuSuballocVerify.alignUp_pageIndex_gt_of_mod_pos
#print axioms GpuSuballocVerify.granularity_bump_advances_page
#print axioms GpuSuballocVerify.resolveGranularityOffset_ge
#print axioms GpuSuballocVerify.resolveGranularityOffset_separates_conflict
#print axioms GpuSuballocVerify.resolveGranularityOffset_preserves_pow2_align
#print axioms GpuSuballocVerify.no_shared_granularity_page_of_separated
#print axioms GpuSuballocVerify.resolved_conflict_disjoint_pages

#print axioms GpuSuballocVerify.Block.disjoint_symm
#print axioms GpuSuballocVerify.Block.disjoint_no_shared_byte
#print axioms GpuSuballocVerify.totalBytes_append
#print axioms GpuSuballocVerify.SortedDisjointFrom_weaken
#print axioms GpuSuballocVerify.SortedDisjointFrom_mem_ge
#print axioms GpuSuballocVerify.SortedDisjointFrom_index_lt
#print axioms GpuSuballocVerify.SortedDisjointFrom_pairwise_disjoint
#print axioms GpuSuballocVerify.insertSorted_totalBytes
#print axioms GpuSuballocVerify.insertSorted_mem
#print axioms GpuSuballocVerify.insertSorted_sorted
#print axioms GpuSuballocVerify.coalesce_totalBytes
#print axioms GpuSuballocVerify.coalesce_sorted
#print axioms GpuSuballocVerify.coalesce_inBounds
#print axioms GpuSuballocVerify.coalesce_disjoint_block
#print axioms GpuSuballocVerify.coalesce_head_offset_ge
#print axioms GpuSuballocVerify.coalesce_strictlySeparated
#print axioms GpuSuballocVerify.Heap.init_valid
#print axioms GpuSuballocVerify.Heap.init_strictlySeparated
#print axioms GpuSuballocVerify.ValidHeap.live_pairwise_disjoint
#print axioms GpuSuballocVerify.ValidHeap.free_pairwise_disjoint
#print axioms GpuSuballocVerify.ValidHeap.live_free_nonoverlap
#print axioms GpuSuballocVerify.splitFreeList_spec
#print axioms GpuSuballocVerify.Heap.alloc_valid
#print axioms GpuSuballocVerify.Heap.alloc_aligned_and_sized
#print axioms GpuSuballocVerify.Heap.alloc_mem_live
#print axioms GpuSuballocVerify.Heap.alloc_inBounds
#print axioms GpuSuballocVerify.Heap.alloc_conserves_bytes
#print axioms GpuSuballocVerify.removeLive_spec
#print axioms GpuSuballocVerify.Heap.freeBlock_valid
#print axioms GpuSuballocVerify.Heap.freeBlock_strictlySeparated
#print axioms GpuSuballocVerify.Heap.freeBlock_conserves_bytes
#print axioms GpuSuballocVerify.ValidHeap.drain_coalesces_to_single_block

-- ============================================================================
-- 3. L4VirtioVerify (32 exported theorems: RingMath 11 + DescriptorChain 12 + DmaIsolation 9)
-- ============================================================================
#print axioms L4VirtioVerify.RingMath.validQueueSize_pos
#print axioms L4VirtioVerify.RingMath.validQueueSize_dvd_u16_size
#print axioms L4VirtioVerify.RingMath.slotIndex_lt_qsize
#print axioms L4VirtioVerify.RingMath.slotMask_eq_slotIndex
#print axioms L4VirtioVerify.RingMath.slotMask_lt_qsize
#print axioms L4VirtioVerify.RingMath.pendingCount_shift_invariant
#print axioms L4VirtioVerify.RingMath.pendingCount_after_enqueue
#print axioms L4VirtioVerify.RingMath.pendingCount_after_enqueue_toNat
#print axioms L4VirtioVerify.RingMath.pendingCount_after_consume_one
#print axioms L4VirtioVerify.RingMath.pendingCount_wraparound_boundary
#print axioms L4VirtioVerify.RingMath.slotIndex_step_mod

#print axioms L4VirtioVerify.DescriptorChain.walkChainAux_length_bounds
#print axioms L4VirtioVerify.DescriptorChain.walkChain_length_le_qsize
#print axioms L4VirtioVerify.DescriptorChain.walkChainAux_all_in_bounds
#print axioms L4VirtioVerify.DescriptorChain.walkChain_all_in_bounds
#print axioms L4VirtioVerify.DescriptorChain.walkChainAux_disjoint_visited
#print axioms L4VirtioVerify.DescriptorChain.walkChainAux_nodup_indices
#print axioms L4VirtioVerify.DescriptorChain.walkChain_nodup_indices
#print axioms L4VirtioVerify.DescriptorChain.walkChain_rejects_oob_head
#print axioms L4VirtioVerify.DescriptorChain.walkChain_rejects_oob_next
#print axioms L4VirtioVerify.DescriptorChain.walkChain_rejects_self_loop
#print axioms L4VirtioVerify.DescriptorChain.walkChainAux_rejects_closed_cycle
#print axioms L4VirtioVerify.DescriptorChain.walkChain_rejects_any_cycle

#print axioms L4VirtioVerify.DmaIsolation.checkedDmaRegion_bounds
#print axioms L4VirtioVerify.DmaIsolation.checkedDmaRegion_rejects_wraparound
#print axioms L4VirtioVerify.DmaIsolation.checkedDmaRegion_rejects_u64_wrap_lt
#print axioms L4VirtioVerify.DmaIsolation.translateDma_sound
#print axioms L4VirtioVerify.DmaIsolation.translateClientDesc_sound
#print axioms L4VirtioVerify.DmaIsolation.validateChainDma_all_contained
#print axioms L4VirtioVerify.DmaIsolation.cross_client_non_interference_slice
#print axioms L4VirtioVerify.DmaIsolation.cross_client_non_interference
#print axioms L4VirtioVerify.DmaIsolation.toctou_snapshot_invariance

-- ============================================================================
-- 4. ProbConsistencyGuard (all 71 exported theorems)
-- ============================================================================
#print axioms ProbConsistencyGuard.Frac.den_int_pos
#print axioms ProbConsistencyGuard.Frac.den_int_nonneg
#print axioms ProbConsistencyGuard.Frac.le_refl
#print axioms ProbConsistencyGuard.Frac.le_trans
#print axioms ProbConsistencyGuard.Frac.le_total
#print axioms ProbConsistencyGuard.Frac.lt_iff_not_le
#print axioms ProbConsistencyGuard.Frac.le_of_equiv
#print axioms ProbConsistencyGuard.Frac.equiv_symm
#print axioms ProbConsistencyGuard.Frac.equiv_mul_left
#print axioms ProbConsistencyGuard.Frac.le_max_left
#print axioms ProbConsistencyGuard.Frac.le_max_right
#print axioms ProbConsistencyGuard.Frac.max_le
#print axioms ProbConsistencyGuard.Frac.min_le_left
#print axioms ProbConsistencyGuard.Frac.min_le_right
#print axioms ProbConsistencyGuard.Frac.le_min
#print axioms ProbConsistencyGuard.Frac.zero_le_iff
#print axioms ProbConsistencyGuard.Frac.le_one_iff
#print axioms ProbConsistencyGuard.Frac.add_le_add
#print axioms ProbConsistencyGuard.Frac.sub_le_sub
#print axioms ProbConsistencyGuard.Frac.mul_le_mul_of_nonneg_left
#print axioms ProbConsistencyGuard.Frac.mul_le_mul_of_nonneg_right
#print axioms ProbConsistencyGuard.Frac.mul_le_mul_nonneg
#print axioms ProbConsistencyGuard.Frac.affine_convex_lower
#print axioms ProbConsistencyGuard.Frac.affine_convex_upper
#print axioms ProbConsistencyGuard.Interval.valid_iff_nonempty
#print axioms ProbConsistencyGuard.Interval.empty_no_witness
#print axioms ProbConsistencyGuard.Interval.inter_contains
#print axioms ProbConsistencyGuard.Interval.inter_tightens
#print axioms ProbConsistencyGuard.Interval.clampUnit_contains

#print axioms ProbConsistencyGuard.sumFin_add
#print axioms ProbConsistencyGuard.sumFin_le
#print axioms ProbConsistencyGuard.sumFin_congr
#print axioms ProbConsistencyGuard.FinDist.mass_le_total
#print axioms ProbConsistencyGuard.FinDist.mass_not_add
#print axioms ProbConsistencyGuard.FinDist.mass_and_add_or
#print axioms ProbConsistencyGuard.FinDist.mass_total_binary
#print axioms ProbConsistencyGuard.FinDist.mass_and_le_left
#print axioms ProbConsistencyGuard.FinDist.mass_and_le_right
#print axioms ProbConsistencyGuard.FinDist.mass_le_or_left
#print axioms ProbConsistencyGuard.FinDist.mass_le_or_right
#print axioms ProbConsistencyGuard.FinDist.prob_in_unit
#print axioms ProbConsistencyGuard.FinDist.prob_not_equiv
#print axioms ProbConsistencyGuard.FinDist.prob_inclusion_exclusion
#print axioms ProbConsistencyGuard.FinDist.prob_total_binary
#print axioms ProbConsistencyGuard.FinDist.prob_and_le_left
#print axioms ProbConsistencyGuard.FinDist.prob_and_le_right
#print axioms ProbConsistencyGuard.FinDist.prob_le_or_left
#print axioms ProbConsistencyGuard.FinDist.prob_le_or_right
#print axioms ProbConsistencyGuard.FinDist.prob_and_lower
#print axioms ProbConsistencyGuard.FinDist.prob_or_upper
#print axioms ProbConsistencyGuard.FinDist.prob_left_le_and_add_one_sub_right
#print axioms ProbConsistencyGuard.FinDist.prob_or_sub_right_le_left

#print axioms ProbConsistencyGuard.frechet_and_sound
#print axioms ProbConsistencyGuard.frechet_or_sound
#print axioms ProbConsistencyGuard.neg_interval_sound
#print axioms ProbConsistencyGuard.back_and_left_sound
#print axioms ProbConsistencyGuard.back_or_left_sound
#print axioms ProbConsistencyGuard.cond_joint_sound
#print axioms ProbConsistencyGuard.total_prob_affine_sound
#print axioms ProbConsistencyGuard.naive_independence_pitfall

#print axioms ProbConsistencyGuard.stateTighter_refl
#print axioms ProbConsistencyGuard.stateTighter_trans
#print axioms ProbConsistencyGuard.updateNode_tighter
#print axioms ProbConsistencyGuard.updateNode_sound
#print axioms ProbConsistencyGuard.initState_sound
#print axioms ProbConsistencyGuard.applyConstraint_monotone
#print axioms ProbConsistencyGuard.applyConstraint_sound
#print axioms ProbConsistencyGuard.propagate_monotone
#print axioms ProbConsistencyGuard.propagate_sound
#print axioms ProbConsistencyGuard.inconsistency_refutation_sound
#print axioms ProbConsistencyGuard.conflicting_conjunction_unsat

-- ============================================================================
-- 5. ClawVMVerify (all 12 theorems: Writeback 10 + Selector 2)
-- ============================================================================
#print axioms ClawVMVerify.clawvm_inv4_batch_toctou_counterexample
#print axioms ClawVMVerify.commitSafe_preserves_inv4
#print axioms ClawVMVerify.validateEntry_never_committed
#print axioms ClawVMVerify.commitSafe_only_commits_validated
#print axioms ClawVMVerify.commitBatchSafe_preserves_inv4
#print axioms ClawVMVerify.clawvm_inv5_dead_in_engine_counterexample
#print axioms ClawVMVerify.commitSafe_enforces_inv5
#print axioms ClawVMVerify.validateEntry_enforces_inv5_when_synced
#print axioms ClawVMVerify.clawvm_rejected_dirty_loss_counterexample
#print axioms ClawVMVerify.selective_clear_preserves_rejected_dirty
#print axioms ClawVMVerify.clawvm_selector_drops_feasible_upgrade_counterexample
#print axioms ClawVMVerify.applyFrontierSteps_budget_safe

-- ============================================================================
-- 6. StenoAudit (all 17 theorems)
-- ============================================================================
#print axioms StenoAudit.insertByRank_head_lt
#print axioms StenoAudit.sortByRank_of_strictlySorted
#print axioms StenoAudit.terminal_failed
#print axioms StenoAudit.terminal_undoFinished
#print axioms StenoAudit.terminal_undoFailed
#print axioms StenoAudit.transition_advances_rank
#print axioms StenoAudit.valid_event_ge_min
#print axioms StenoAudit.replayFrom_strictlySorted
#print axioms StenoAudit.sortByRank_preserves_valid_replay
#print axioms StenoAudit.replay_length_le_four
#print axioms StenoAudit.unwinding_monotone
#print axioms StenoAudit.replayFrom_preserves_unwindingInv
#print axioms StenoAudit.undoFailed_implies_unwinding
#print axioms StenoAudit.recovery_active_or_stuck_child_requires_succeeded_parent
#print axioms StenoAudit.recovery_unwinding_parent_restricts_child
#print axioms StenoAudit.recovery_uncompleted_parent_implies_child_neverStarted
#print axioms StenoAudit.recovery_neverStarted_child_always_valid

-- ============================================================================
-- 7. SqlRewriteGuard (all 28 theorems)
-- ============================================================================
#print axioms SqlRewriteGuard.intEq_true_of_eq
#print axioms SqlRewriteGuard.intEq_false_of_ne
#print axioms SqlRewriteGuard.not_in_rewrite_unsound
#print axioms SqlRewriteGuard.wherePasses_and3
#print axioms SqlRewriteGuard.neq_iff_not_eq_some
#print axioms SqlRewriteGuard.not_in_rewrite_sound_when_not_null
#print axioms SqlRewriteGuard.rls_tenant_isolation_sound
#print axioms SqlRewriteGuard.or_injection_breaks_naive_where
#print axioms SqlRewriteGuard.not3_involutive
#print axioms SqlRewriteGuard.de_morgan_and3
#print axioms SqlRewriteGuard.de_morgan_or3
#print axioms SqlRewriteGuard.and3_comm
#print axioms SqlRewriteGuard.or3_comm
#print axioms SqlRewriteGuard.and3_assoc
#print axioms SqlRewriteGuard.or3_assoc
#print axioms SqlRewriteGuard.and3_idem
#print axioms SqlRewriteGuard.or3_idem
#print axioms SqlRewriteGuard.and3_or3_distrib_left
#print axioms SqlRewriteGuard.or3_and3_distrib_left
#print axioms SqlRewriteGuard.wherePasses_or3
#print axioms SqlRewriteGuard.wherePasses_not3_unsound
#print axioms SqlRewriteGuard.isDistinctFrom_null_safe
#print axioms SqlRewriteGuard.isDistinctFrom_refl_false
#print axioms SqlRewriteGuard.isDistinctFrom_symm
#print axioms SqlRewriteGuard.coalesce_some_left
#print axioms SqlRewriteGuard.coalesce_none_left
#print axioms SqlRewriteGuard.coalesce_assoc
#print axioms SqlRewriteGuard.sum_filter_null_invariant

-- ============================================================================
-- 8. Finitum (all 106 exported theorems across all 8 submodules)
-- ============================================================================
#print axioms Finitum.Causality.ite_true_eq
#print axioms Finitum.Causality.ite_false_eq
#print axioms Finitum.Causality.absInt_le_iff
#print axioms Finitum.Causality.lt_absInt_iff
#print axioms Finitum.Causality.iterate_succ_right
#print axioms Finitum.Causality.finite_causal_light_cone
#print axioms Finitum.Causality.finite_causal_light_cone_abs
#print axioms Finitum.Causality.outside_light_cone_invariant
#print axioms Finitum.Causality.rule30_left_toggle
#print axioms Finitum.Causality.rule30Step_isRadiusOneLocal
#print axioms Finitum.Causality.rule30_quiet_ahead_of_front
#print axioms Finitum.Causality.rule30_sharp_light_cone_edge

#print axioms Finitum.Conservation.xorVec_cancel_left
#print axioms Finitum.Conservation.xorVec_cancel_right
#print axioms Finitum.Conservation.timeReverse_involutive
#print axioms Finitum.Conservation.rca_time_reversal_bijective
#print axioms Finitum.Conservation.stepInverse_step
#print axioms Finitum.Conservation.step_stepInverse
#print axioms Finitum.Conservation.step_injective
#print axioms Finitum.Conservation.iteratePhase_inverse_cancel
#print axioms Finitum.Conservation.hppBlock_involutive
#print axioms Finitum.Conservation.hppBlock_conserves_popcount
#print axioms Finitum.Conservation.hppBlock_conserves_momentum
#print axioms Finitum.Conservation.hppGrid_conserves_popcount
#print axioms Finitum.Conservation.hpp_all16_bijection_witness

#print axioms Finitum.Landauer.punchOut_injective
#print axioms Finitum.Landauer.fin_succ_not_injective
#print axioms Finitum.Landauer.finite_compression_collision
#print axioms Finitum.Landauer.two_pow_pos
#print axioms Finitum.Landauer.two_pow_strict_mono
#print axioms Finitum.Landauer.bitvec_quantization_collision
#print axioms Finitum.Landauer.convex_sum_identity
#print axioms Finitum.Landauer.ediv_le_of_le_mul
#print axioms Finitum.Landauer.ite_true_eq
#print axioms Finitum.Landauer.ite_false_eq
#print axioms Finitum.Landauer.min_le_left_and_right
#print axioms Finitum.Landauer.left_and_right_le_max
#print axioms Finitum.Landauer.robin_thermodynamic_bounds
#print axioms Finitum.Landauer.robin_monotone_cooling
#print axioms Finitum.Landauer.stencil3_maximum_principle
#print axioms Finitum.Landauer.supercritical_cfl_violates_positivity

#print axioms Finitum.Scaling.finSum_zero
#print axioms Finitum.Scaling.finSum_congr
#print axioms Finitum.Scaling.finSum_add
#print axioms Finitum.Scaling.finSum_mul_left
#print axioms Finitum.Scaling.finSum_comm
#print axioms Finitum.Scaling.pi_group_log_invariant
#print axioms Finitum.Scaling.pi_group_rat_power_invariant
#print axioms Finitum.Scaling.fourier_in_nullspace
#print axioms Finitum.Scaling.biot_in_nullspace
#print axioms Finitum.Scaling.stefan_in_nullspace
#print axioms Finitum.Scaling.courant_in_nullspace
#print axioms Finitum.Scaling.all_canonical_pi_groups_dimensionless

#print axioms Finitum.Precision.absInt_nonneg
#print axioms Finitum.Precision.eq_zero_of_absInt_eq_zero
#print axioms Finitum.Precision.ediv_emod_decomp
#print axioms Finitum.Precision.stagnation_deadzone
#print axioms Finitum.Precision.stagnation_deadzone_grid
#print axioms Finitum.Precision.roundStep_one
#print axioms Finitum.Precision.unshifted_freezes_forever
#print axioms Finitum.Precision.earth_288K_fp32_stagnation_witness
#print axioms Finitum.Precision.cmb_2_725K_stagnation_witness
#print axioms Finitum.Precision.shifted_perturbation_exact
#print axioms Finitum.Precision.shifted_recenter_lossless
#print axioms Finitum.Precision.iterateShifted_total
#print axioms Finitum.Precision.int_pow_nonneg
#print axioms Finitum.Precision.int_pow_pos
#print axioms Finitum.Precision.defect_correction_contraction
#print axioms Finitum.Precision.defect_correction_reaches_exact_zero

#print axioms Finitum.Operators.State.ext
#print axioms Finitum.Operators.bne_right_comm
#print axioms Finitum.Operators.bne_cancel_right
#print axioms Finitum.Operators.evalGate_involutive
#print axioms Finitum.Operators.ite_true_eq
#print axioms Finitum.Operators.ite_false_eq
#print axioms Finitum.Operators.nat_beq_self
#print axioms Finitum.Operators.bool_eq_false_of_not_true
#print axioms Finitum.Operators.evalGate_untouched
#print axioms Finitum.Operators.evalGate_congr_touched
#print axioms Finitum.Operators.disjointSupport_separates
#print axioms Finitum.Operators.evalGate_phase
#print axioms Finitum.Operators.phaseDelta_invariant_of_untouched
#print axioms Finitum.Operators.disjointSupport_commute
#print axioms Finitum.Operators.evalCircuit_pushAdjacent
#print axioms Finitum.Operators.length_pushAdjacent_le
#print axioms Finitum.Operators.evalCircuit_cancelAdjacent
#print axioms Finitum.Operators.length_cancelAdjacent_le
#print axioms Finitum.Operators.evalCircuit_insertOrCancel
#print axioms Finitum.Operators.length_insertOrCancel_le
#print axioms Finitum.Operators.evalCircuit_optimize
#print axioms Finitum.Operators.optimize_length_le
#print axioms Finitum.Operators.nonlocal_commutation_cancellation_witness

#print axioms Finitum.Epistemology.tiny_sample_never_ships
#print axioms Finitum.Epistemology.zero_discordance_never_ships
#print axioms Finitum.Epistemology.gateVerdict_eq_ship_iff
#print axioms Finitum.Epistemology.ship_antitone_in_lost
#print axioms Finitum.Epistemology.verdictRank_antitone_in_lost
#print axioms Finitum.Epistemology.choose_zero_right
#print axioms Finitum.Epistemology.choose_eq_zero_of_lt
#print axioms Finitum.Epistemology.choose_self
#print axioms Finitum.Epistemology.choose_symm
#print axioms Finitum.Epistemology.binom_tail_symm
#print axioms Finitum.Epistemology.binomLowerTail_pascal_step
#print axioms Finitum.Epistemology.binom_total_eq_two_pow
#print axioms Finitum.Epistemology.epistemic_gate_concrete_witness

#print axioms Finitum.AxiomAudit.all_exported_certificates_constructive

-- ============================================================================
-- 9. CircuitVerify (all 38 theorems)
-- ============================================================================
#print axioms CircuitVerify.ite_true_eq
#print axioms CircuitVerify.ite_false_eq
#print axioms CircuitVerify.bne_self_right
#print axioms CircuitVerify.swapMap_involutive
#print axioms CircuitVerify.x_involutive
#print axioms CircuitVerify.cx_involutive
#print axioms CircuitVerify.swap_involutive
#print axioms CircuitVerify.ccx_involutive
#print axioms CircuitVerify.cswap_involutive
#print axioms CircuitVerify.nat_beq_self
#print axioms CircuitVerify.nat_beq_false_of_ne
#print axioms CircuitVerify.nat_bne_true_of_ne
#print axioms CircuitVerify.ne_of_bne_true
#print axioms CircuitVerify.applyGate_involutive
#print axioms CircuitVerify.applyGate_injective
#print axioms CircuitVerify.illFormed_cx_not_involutive
#print axioms CircuitVerify.evalCircuit_nil
#print axioms CircuitVerify.evalCircuit_append
#print axioms CircuitVerify.evalCircuit_cancel_pair
#print axioms CircuitVerify.gateEq_self
#print axioms CircuitVerify.eq_of_gateEq_true
#print axioms CircuitVerify.evalCircuit_pushCancel
#print axioms CircuitVerify.pushCancel_length_le
#print axioms CircuitVerify.evalCircuit_cancelAdjacentInverses
#print axioms CircuitVerify.cancelAdjacentInverses_length_le
#print axioms CircuitVerify.cancelAdjacentInverses_pair_eq_nil
#print axioms CircuitVerify.eq_false_of_not_eq_true
#print axioms CircuitVerify.applyGate_untouched
#print axioms CircuitVerify.applyGate_congr_on_support
#print axioms CircuitVerify.disjointWires_separates
#print axioms CircuitVerify.disjointWires_commute
#print axioms CircuitVerify.evalCircuit_commute_adjacent
#print axioms CircuitVerify.fredkin_wire_a_bool
#print axioms CircuitVerify.fredkin_wire_b_bool
#print axioms CircuitVerify.cswap_decompose_ccx_sound
#print axioms CircuitVerify.stage_order_ccx_pair_012
#print axioms CircuitVerify.stage_order_cswap_pair_012
#print axioms CircuitVerify.stage_order_ccx_general

-- ============================================================================
-- 10. DelegatedMcpIfc (all 64 exported theorems)
-- ============================================================================
-- Lattice, CapSet, and SessionMap (26 theorems)
#print axioms DelegatedMcpIfc.Label.rank_injective
#print axioms DelegatedMcpIfc.Label.le_refl
#print axioms DelegatedMcpIfc.Label.le_trans
#print axioms DelegatedMcpIfc.Label.le_antisymm
#print axioms DelegatedMcpIfc.Label.le_total
#print axioms DelegatedMcpIfc.Label.ble_eq_true_iff
#print axioms DelegatedMcpIfc.Label.bot_le
#print axioms DelegatedMcpIfc.Label.le_top
#print axioms DelegatedMcpIfc.Label.le_join_left
#print axioms DelegatedMcpIfc.Label.le_join_right
#print axioms DelegatedMcpIfc.Label.join_le
#print axioms DelegatedMcpIfc.Label.join_idem
#print axioms DelegatedMcpIfc.Label.join_comm
#print axioms DelegatedMcpIfc.Label.join_assoc
#print axioms DelegatedMcpIfc.Label.meet_le_left
#print axioms DelegatedMcpIfc.Label.meet_le_right
#print axioms DelegatedMcpIfc.Label.le_meet
#print axioms DelegatedMcpIfc.CapSet.subset_iff_hasBit
#print axioms DelegatedMcpIfc.CapSet.subset_refl
#print axioms DelegatedMcpIfc.CapSet.subset_trans
#print axioms DelegatedMcpIfc.CapSet.subset_antisymm
#print axioms DelegatedMcpIfc.CapSet.subsetB_eq_true_iff
#print axioms DelegatedMcpIfc.CapSet.inter_subset_left
#print axioms DelegatedMcpIfc.CapSet.inter_subset_right
#print axioms DelegatedMcpIfc.CapSet.subset_inter
#print axioms DelegatedMcpIfc.SessionMap.find_upsert
-- Policy and Glob Specification (8 theorems)
#print axioms DelegatedMcpIfc.globMatch_sound
#print axioms DelegatedMcpIfc.globMatch_complete
#print axioms DelegatedMcpIfc.globMatch_iff_spec
#print axioms DelegatedMcpIfc.unlisted_server_resolves_none
#print axioms DelegatedMcpIfc.flat_server_resolves_label
#print axioms DelegatedMcpIfc.keyed_missing_arg_resolves_none
#print axioms DelegatedMcpIfc.firstMatchingRule_mem
#print axioms DelegatedMcpIfc.rule_caps_subset_rawRuleCaps
-- Monitor Refinement and Causal Simulation (10 theorems)
#print axioms DelegatedMcpIfc.impl_eq_spec
#print axioms DelegatedMcpIfc.step_spec_det
#print axioms DelegatedMcpIfc.impl_iff_spec
#print axioms DelegatedMcpIfc.run_refines_step
#print axioms DelegatedMcpIfc.run_iff_spec
#print axioms DelegatedMcpIfc.runTrace_length
#print axioms DelegatedMcpIfc.init_simulates_causal
#print axioms DelegatedMcpIfc.step_preserves_causal_simulation
#print axioms DelegatedMcpIfc.causal_label_monotone_on_toolCall
#print axioms DelegatedMcpIfc.returned_child_inactive
-- Multi-Agent Safety, Attenuation, Kill Switch, and Liveness (14 theorems)
#print axioms DelegatedMcpIfc.unmatched_or_unlisted_denied
#print axioms DelegatedMcpIfc.deny_rule_always_denies
#print axioms DelegatedMcpIfc.no_delegated_exfiltration
#print axioms DelegatedMcpIfc.capability_attenuation_monotone
#print axioms DelegatedMcpIfc.spawned_child_caps_subset_parent
#print axioms DelegatedMcpIfc.delegation_chain_caps_monotone
#print axioms DelegatedMcpIfc.no_delegated_untrusted_steering
#print axioms DelegatedMcpIfc.approval_cannot_exfiltrate
#print axioms DelegatedMcpIfc.stopped_sticky
#print axioms DelegatedMcpIfc.kill_switch_global_halt
#print axioms DelegatedMcpIfc.safe_allow_executes
#print axioms DelegatedMcpIfc.safe_ask_prompts_without_approval
#print axioms DelegatedMcpIfc.safe_ask_executes_on_approve
#print axioms DelegatedMcpIfc.safe_spawn_and_return_execute
-- Mutant Counterexample Refutations (6 theorems)
#print axioms DelegatedMcpIfc.mutant1_violates_no_delegated_exfiltration
#print axioms DelegatedMcpIfc.mutant2_violates_no_delegated_untrusted_steering
#print axioms DelegatedMcpIfc.mutant3_violates_approval_cannot_exfiltrate
#print axioms DelegatedMcpIfc.mutant3_violates_no_delegated_exfiltration
#print axioms DelegatedMcpIfc.mutant4_violates_capability_attenuation
#print axioms DelegatedMcpIfc.verified_engine_satisfies_all_four_mutant_specs

-- ============================================================================
-- 11. CompositionalGridSynth (all 158 exported theorems)
-- ============================================================================
-- Grid (51 theorems)
#print axioms CompositionalGridSynth.nat_beq_eq_true_iff
#print axioms CompositionalGridSynth.nat_beq_self
#print axioms CompositionalGridSynth.nat_beq_eq_false_of_ne
#print axioms CompositionalGridSynth.nat_ne_of_beq_eq_false
#print axioms CompositionalGridSynth.nat_bne_eq_true_of_ne
#print axioms CompositionalGridSynth.nat_ne_of_bne_eq_true
#print axioms CompositionalGridSynth.allBelow_eq_true_iff
#print axioms CompositionalGridSynth.Grid.ext
#print axioms CompositionalGridSynth.Grid.eqBool_eq_true_iff
#print axioms CompositionalGridSynth.Grid.height_ofFn
#print axioms CompositionalGridSynth.Grid.width_ofFn
#print axioms CompositionalGridSynth.Grid.cell_ofFn_in
#print axioms CompositionalGridSynth.Grid.cell_ofFn_oob
#print axioms CompositionalGridSynth.Grid.height_map
#print axioms CompositionalGridSynth.Grid.width_map
#print axioms CompositionalGridSynth.Grid.cell_map_in
#print axioms CompositionalGridSynth.Grid.map_id
#print axioms CompositionalGridSynth.Grid.map_comp
#print axioms CompositionalGridSynth.height_rot90
#print axioms CompositionalGridSynth.width_rot90
#print axioms CompositionalGridSynth.height_rot180
#print axioms CompositionalGridSynth.width_rot180
#print axioms CompositionalGridSynth.height_rot270
#print axioms CompositionalGridSynth.width_rot270
#print axioms CompositionalGridSynth.height_flipH
#print axioms CompositionalGridSynth.width_flipH
#print axioms CompositionalGridSynth.height_flipV
#print axioms CompositionalGridSynth.width_flipV
#print axioms CompositionalGridSynth.height_transpose
#print axioms CompositionalGridSynth.width_transpose
#print axioms CompositionalGridSynth.applyD4Code_id
#print axioms CompositionalGridSynth.applyD4Code_comp
#print axioms CompositionalGridSynth.rot90_rot90_eq_rot180
#print axioms CompositionalGridSynth.rot90_rot180_eq_rot270
#print axioms CompositionalGridSynth.rot90_rot270_id
#print axioms CompositionalGridSynth.rot90_four_id
#print axioms CompositionalGridSynth.rot180_rot180_id
#print axioms CompositionalGridSynth.flipH_flipH_id
#print axioms CompositionalGridSynth.flipV_flipV_id
#print axioms CompositionalGridSynth.transpose_transpose_id
#print axioms CompositionalGridSynth.rot90_flipH_eq_flipH_rot270
#print axioms CompositionalGridSynth.flipH_rot90_eq_transpose
#print axioms CompositionalGridSynth.rot180_flipH_eq_flipV
#print axioms CompositionalGridSynth.transpose_flipV_eq_rot90
#print axioms CompositionalGridSynth.flipV_transpose_eq_rot270
#print axioms CompositionalGridSynth.applyD4Code_map_comm
#print axioms CompositionalGridSynth.recolorGrid_self_id
#print axioms CompositionalGridSynth.recolorGrid_shadow
#print axioms CompositionalGridSynth.maskColorGrid_idem
#print axioms CompositionalGridSynth.maskColorGrid_diff_zero
#print axioms CompositionalGridSynth.recolorGrid_after_maskColor_noop
-- Invariants (40 theorems)
#print axioms CompositionalGridSynth.sumRange_congr
#print axioms CompositionalGridSynth.sumRange_zero
#print axioms CompositionalGridSynth.sumRange_add
#print axioms CompositionalGridSynth.sumRange_le
#print axioms CompositionalGridSynth.sumRange_succ_left
#print axioms CompositionalGridSynth.sumRange_rev
#print axioms CompositionalGridSynth.sumRange_comm
#print axioms CompositionalGridSynth.sumRange_pos_iff
#print axioms CompositionalGridSynth.sumGrid_applyD4Code
#print axioms CompositionalGridSynth.colorCount_rot90
#print axioms CompositionalGridSynth.colorCount_rot180
#print axioms CompositionalGridSynth.colorCount_rot270
#print axioms CompositionalGridSynth.colorCount_flipH
#print axioms CompositionalGridSynth.colorCount_flipV
#print axioms CompositionalGridSynth.colorCount_transpose
#print axioms CompositionalGridSynth.nonzeroCount_applyD4Code
#print axioms CompositionalGridSynth.isometry_area_invariant
#print axioms CompositionalGridSynth.maskColor_nonzero_le
#print axioms CompositionalGridSynth.recolor_nonzero_le
#print axioms CompositionalGridSynth.shapeCompatible_refl
#print axioms CompositionalGridSynth.shapeCompatible_symm
#print axioms CompositionalGridSynth.shapeCompatible_trans
#print axioms CompositionalGridSynth.shapeCompatible_applyD4Code
#print axioms CompositionalGridSynth.shapeCompatible_map
#print axioms CompositionalGridSynth.mem_rangeUp_iff
#print axioms CompositionalGridSynth.hasNat_append
#print axioms CompositionalGridSynth.hasNat_eq_true_iff
#print axioms CompositionalGridSynth.hasNat_map_of_hasNat
#print axioms CompositionalGridSynth.hasNat_dedupNat
#print axioms CompositionalGridSynth.dedupNat_map_length_le
#print axioms CompositionalGridSynth.noDupNat_dedupNat
#print axioms CompositionalGridSynth.hasNat_removeNat_other
#print axioms CompositionalGridSynth.hasNat_removeNat_self
#print axioms CompositionalGridSynth.noDupNat_removeNat
#print axioms CompositionalGridSynth.length_removeNat_add_one
#print axioms CompositionalGridSynth.noDupNat_length_le
#print axioms CompositionalGridSynth.gridCells_map
#print axioms CompositionalGridSynth.distinctColors_map_le
#print axioms CompositionalGridSynth.hasNat_gridCells_iff_colorCount_pos
#print axioms CompositionalGridSynth.distinctColors_applyD4Code
-- DSL (18 theorems)
#print axioms CompositionalGridSynth.D4Op.ofCode_toCode
#print axioms CompositionalGridSynth.D4Op.toCode_ofCode
#print axioms CompositionalGridSynth.D4Op.seq_assoc
#print axioms CompositionalGridSynth.D4Op.seq_id_left
#print axioms CompositionalGridSynth.D4Op.seq_id_right
#print axioms CompositionalGridSynth.D4Op.seq_inv_left
#print axioms CompositionalGridSynth.D4Op.seq_inv_right
#print axioms CompositionalGridSynth.D4Op.primCount_seq_le
#print axioms CompositionalGridSynth.D4Op.eval_id
#print axioms CompositionalGridSynth.D4Op.eval_seq
#print axioms CompositionalGridSynth.D4Op.eval_map_comm
#print axioms CompositionalGridSynth.cost_eq_zero_iff
#print axioms CompositionalGridSynth.cost_pos_iff
#print axioms CompositionalGridSynth.stepCount_le_cost
#print axioms CompositionalGridSynth.eval_seq_assoc
#print axioms CompositionalGridSynth.shapeCompatible_eval
#print axioms CompositionalGridSynth.distinctColors_eval_le
#print axioms CompositionalGridSynth.paletteBound_eval
-- Canonical (38 theorems)
#print axioms CompositionalGridSynth.ColorOp.eval_toProg
#print axioms CompositionalGridSynth.ColorOp.cost_toProg
#print axioms CompositionalGridSynth.ColorOp.stepCount_toProg
#print axioms CompositionalGridSynth.evalColorOps_append
#print axioms CompositionalGridSynth.d4_comm_colorOp
#print axioms CompositionalGridSynth.d4_comm_colorOps
#print axioms CompositionalGridSynth.evalColorOps_insertColorOp
#print axioms CompositionalGridSynth.length_insertColorOp_le
#print axioms CompositionalGridSynth.evalColorOps_reduceColorOps
#print axioms CompositionalGridSynth.length_reduceColorOps_le
#print axioms CompositionalGridSynth.isReducedColorOps_tail
#print axioms CompositionalGridSynth.isReducedColorOps_head_nonid
#print axioms CompositionalGridSynth.isReducedColorOps_insertColorOp
#print axioms CompositionalGridSynth.isReducedColorOps_reduceColorOps
#print axioms CompositionalGridSynth.insertColorOp_of_valid
#print axioms CompositionalGridSynth.reduceColorOps_of_isReduced
#print axioms CompositionalGridSynth.extract_sound
#print axioms CompositionalGridSynth.extract_primCount_le
#print axioms CompositionalGridSynth.D4Op.length_toProgs
#print axioms CompositionalGridSynth.evalList_append
#print axioms CompositionalGridSynth.eval_ofPrims
#print axioms CompositionalGridSynth.D4Op.evalList_toProgs
#print axioms CompositionalGridSynth.evalList_map_toProg
#print axioms CompositionalGridSynth.chainCost_mono
#print axioms CompositionalGridSynth.chainCost_add_le
#print axioms CompositionalGridSynth.chainCost_stepCount_le_cost
#print axioms CompositionalGridSynth.cost_ofPrims_unit
#print axioms CompositionalGridSynth.stepCount_ofPrims_unit
#print axioms CompositionalGridSynth.D4Op.unit_cost_toProgs
#print axioms CompositionalGridSynth.D4Op.unit_stepCount_toProgs
#print axioms CompositionalGridSynth.canonicalize_sound
#print axioms CompositionalGridSynth.canonicalize_cost_le
#print axioms CompositionalGridSynth.canonicalize_stepCount_le
#print axioms CompositionalGridSynth.canonicalize_idempotent
#print axioms CompositionalGridSynth.canonicalize_rot90_four
#print axioms CompositionalGridSynth.canonicalize_rot90_flipH
#print axioms CompositionalGridSynth.canonicalize_recolor_self
#print axioms CompositionalGridSynth.canonicalize_maskColor_idem
-- Pruning (11 theorems)
#print axioms CompositionalGridSynth.obsEquivOn_refl
#print axioms CompositionalGridSynth.obsEquivOn_symm
#print axioms CompositionalGridSynth.obsEquivOn_trans
#print axioms CompositionalGridSynth.obsEquivOn_seq_congr
#print axioms CompositionalGridSynth.obsEquiv_satisfies_iff
#print axioms CompositionalGridSynth.obsEquiv_prune_complete
#print axioms CompositionalGridSynth.shapeCompatible_prune_sound
#print axioms CompositionalGridSynth.paletteBound_prune_sound
#print axioms CompositionalGridSynth.prefix_invariant_prune_sound
#print axioms CompositionalGridSynth.pruned_search_complete
#print axioms CompositionalGridSynth.pruned_search_complete_fixed_point

-- ============================================================================
-- 12. LyapunovLean4 (all 93 exported theorems)
-- ============================================================================
-- QRat (51 theorems)
#print axioms LyapunovLean4.QRat.den_int_pos
#print axioms LyapunovLean4.QRat.den_int_nonneg
#print axioms LyapunovLean4.QRat.den_int_ne_zero
#print axioms LyapunovLean4.QRat.eqv_refl
#print axioms LyapunovLean4.QRat.eqv_symm
#print axioms LyapunovLean4.QRat.eqv_trans
#print axioms LyapunovLean4.QRat.reduce_eqv
#print axioms LyapunovLean4.QRat.eqv_zero_iff
#print axioms LyapunovLean4.QRat.zero_le_iff
#print axioms LyapunovLean4.QRat.zero_lt_iff
#print axioms LyapunovLean4.QRat.lt_zero_iff
#print axioms LyapunovLean4.QRat.add_congr
#print axioms LyapunovLean4.QRat.neg_congr
#print axioms LyapunovLean4.QRat.sub_congr
#print axioms LyapunovLean4.QRat.mul_congr
#print axioms LyapunovLean4.QRat.pow_congr
#print axioms LyapunovLean4.QRat.add_comm_eqv
#print axioms LyapunovLean4.QRat.add_assoc_eqv
#print axioms LyapunovLean4.QRat.zero_add_eqv
#print axioms LyapunovLean4.QRat.add_zero_eqv
#print axioms LyapunovLean4.QRat.add_neg_eqv
#print axioms LyapunovLean4.QRat.neg_zero_eqv
#print axioms LyapunovLean4.QRat.neg_add_eqv
#print axioms LyapunovLean4.QRat.sub_eq_add_neg_eqv
#print axioms LyapunovLean4.QRat.mul_comm_eqv
#print axioms LyapunovLean4.QRat.mul_assoc_eqv
#print axioms LyapunovLean4.QRat.one_mul_eqv
#print axioms LyapunovLean4.QRat.mul_one_eqv
#print axioms LyapunovLean4.QRat.zero_mul_eqv
#print axioms LyapunovLean4.QRat.mul_zero_eqv
#print axioms LyapunovLean4.QRat.neg_mul_eqv
#print axioms LyapunovLean4.QRat.mul_neg_eqv
#print axioms LyapunovLean4.QRat.left_distrib_eqv
#print axioms LyapunovLean4.QRat.right_distrib_eqv
#print axioms LyapunovLean4.QRat.le_refl
#print axioms LyapunovLean4.QRat.le_of_lt
#print axioms LyapunovLean4.QRat.le_of_eqv
#print axioms LyapunovLean4.QRat.le_trans
#print axioms LyapunovLean4.QRat.lt_of_lt_of_le
#print axioms LyapunovLean4.QRat.lt_of_le_of_lt
#print axioms LyapunovLean4.QRat.le_congr
#print axioms LyapunovLean4.QRat.lt_congr
#print axioms LyapunovLean4.QRat.lt_zero_of_neg_pos
#print axioms LyapunovLean4.QRat.sq_nonneg
#print axioms LyapunovLean4.QRat.sq_pos_of_not_eqv_zero
#print axioms LyapunovLean4.QRat.mul_nonneg
#print axioms LyapunovLean4.QRat.mul_pos
#print axioms LyapunovLean4.QRat.add_nonneg
#print axioms LyapunovLean4.QRat.add_pos_of_pos_of_nonneg
#print axioms LyapunovLean4.QRat.add_pos_of_nonneg_of_pos
#print axioms LyapunovLean4.QRat.le_add_of_nonneg_right
-- Poly2 (19 theorems)
#print axioms LyapunovLean4.add_four_swap
#print axioms LyapunovLean4.mul_left_comm_eqv
#print axioms LyapunovLean4.evalUni_addUni
#print axioms LyapunovLean4.evalUni_negUni
#print axioms LyapunovLean4.evalUni_scaleUni
#print axioms LyapunovLean4.evalUni_mulUni
#print axioms LyapunovLean4.evalUni_of_isZeroUni
#print axioms LyapunovLean4.evalUni_of_coeffEqvUni
#print axioms LyapunovLean4.evalBi_addBi
#print axioms LyapunovLean4.evalBi_negBi
#print axioms LyapunovLean4.evalBi_scaleRowBi
#print axioms LyapunovLean4.evalBi_mulBi
#print axioms LyapunovLean4.evalBi_powBi
#print axioms LyapunovLean4.evalBi_of_isZeroBi
#print axioms LyapunovLean4.evalBi_of_coeffEqvBi
#print axioms LyapunovLean4.PolyExpr.eval_congr
#print axioms LyapunovLean4.PolyExpr.eval_toBiPoly
#print axioms LyapunovLean4.PolyExpr.eval_eqv_of_coeffEqv
#print axioms LyapunovLean4.PolyExpr.lieDeriv_add_eval
-- SOS (10 theorems)
#print axioms LyapunovLean4.SOSDecomp.core_nonneg
#print axioms LyapunovLean4.SOSDecomp.core_pos_of_nonzero
#print axioms LyapunovLean4.SOSDecomp.extra_nonneg
#print axioms LyapunovLean4.SOSDecomp.poly_ge_core_of_valid
#print axioms LyapunovLean4.SOSDecomp.poly_nonneg_of_valid
#print axioms LyapunovLean4.SOSDecomp.poly_pos_of_valid
#print axioms LyapunovLean4.lieDeriv_neg_of_valid
#print axioms LyapunovLean4.lyapunov_certificate_sound
#print axioms LyapunovLean4.switched_lyapunov_certificate_sound
#print axioms LyapunovLean4.refute_lie_descent_of_witness
-- Certificates (13 theorems)
#print axioms LyapunovLean4.Certificates.CubicDampedOscillator.cubic_damped_oscillator_certificate_verified
#print axioms LyapunovLean4.Certificates.CubicDampedOscillator.cubic_damped_oscillator_pos_def
#print axioms LyapunovLean4.Certificates.CubicDampedOscillator.cubic_damped_oscillator_radially_coercive
#print axioms LyapunovLean4.Certificates.CubicDampedOscillator.cubic_damped_oscillator_strict_lie_descent
#print axioms LyapunovLean4.Certificates.SwitchedThermalActuator.switched_thermal_actuator_switched_certificate_verified
#print axioms LyapunovLean4.Certificates.SwitchedThermalActuator.switched_thermal_actuator_pos_def
#print axioms LyapunovLean4.Certificates.SwitchedThermalActuator.switched_thermal_actuator_radially_coercive
#print axioms LyapunovLean4.Certificates.SwitchedThermalActuator.switched_thermal_actuator_strict_lie_descent_all_modes
#print axioms LyapunovLean4.Certificates.AdversarialWedgeSystem.adversarial_wedge_system_certificate_verified
#print axioms LyapunovLean4.Certificates.AdversarialWedgeSystem.adversarial_wedge_system_pos_def
#print axioms LyapunovLean4.Certificates.AdversarialWedgeSystem.adversarial_wedge_system_radially_coercive
#print axioms LyapunovLean4.Certificates.AdversarialWedgeSystem.adversarial_wedge_system_strict_lie_descent
#print axioms LyapunovLean4.Certificates.AdversarialWedgeSystem.adversarial_wedge_system_false_candidate_refuted

-- ============================================================================
-- 13. CadPegSafety (all 110 exported theorems)
-- ============================================================================
-- Rational & Interval Projection Primitives (81 theorems)
#print axioms CadPegSafety.QRat.den_int_pos
#print axioms CadPegSafety.QRat.den_int_nonneg
#print axioms CadPegSafety.QRat.eqv_refl
#print axioms CadPegSafety.QRat.eqv_symm
#print axioms CadPegSafety.QRat.eqv_trans
#print axioms CadPegSafety.QRat.zero_le_iff
#print axioms CadPegSafety.QRat.zero_lt_iff
#print axioms CadPegSafety.QRat.lt_zero_iff
#print axioms CadPegSafety.QRat.two_pos
#print axioms CadPegSafety.QRat.two_nonneg
#print axioms CadPegSafety.QRat.natAbs_eq_of_pos
#print axioms CadPegSafety.QRat.le_divPos_iff
#print axioms CadPegSafety.QRat.divPos_le_iff
#print axioms CadPegSafety.QRat.not_lt_iff_le
#print axioms CadPegSafety.QRat.not_le_iff_lt
#print axioms CadPegSafety.QRat.le_refl
#print axioms CadPegSafety.QRat.le_of_lt
#print axioms CadPegSafety.QRat.le_of_eqv
#print axioms CadPegSafety.QRat.le_total
#print axioms CadPegSafety.QRat.le_trans
#print axioms CadPegSafety.QRat.lt_of_lt_of_le
#print axioms CadPegSafety.QRat.lt_of_le_of_lt
#print axioms CadPegSafety.QRat.le_congr
#print axioms CadPegSafety.QRat.lt_congr
#print axioms CadPegSafety.QRat.add_congr
#print axioms CadPegSafety.QRat.neg_congr
#print axioms CadPegSafety.QRat.sub_congr
#print axioms CadPegSafety.QRat.mul_congr
#print axioms CadPegSafety.QRat.add_comm_eqv
#print axioms CadPegSafety.QRat.add_assoc_eqv
#print axioms CadPegSafety.QRat.zero_add_eqv
#print axioms CadPegSafety.QRat.add_zero_eqv
#print axioms CadPegSafety.QRat.add_neg_eqv
#print axioms CadPegSafety.QRat.sub_self_eqv
#print axioms CadPegSafety.QRat.sub_add_cancel_eqv
#print axioms CadPegSafety.QRat.add_sub_cancel_eqv
#print axioms CadPegSafety.QRat.mul_comm_eqv
#print axioms CadPegSafety.QRat.mul_assoc_eqv
#print axioms CadPegSafety.QRat.neg_mul_eqv
#print axioms CadPegSafety.QRat.mul_neg_eqv
#print axioms CadPegSafety.QRat.left_distrib_eqv
#print axioms CadPegSafety.QRat.right_distrib_eqv
#print axioms CadPegSafety.QRat.neg_neg
#print axioms CadPegSafety.QRat.neg_le_neg_iff
#print axioms CadPegSafety.QRat.neg_le_iff
#print axioms CadPegSafety.QRat.le_neg_iff
#print axioms CadPegSafety.QRat.neg_nonpos_of_nonneg
#print axioms CadPegSafety.QRat.mul_nonneg
#print axioms CadPegSafety.QRat.mul_pos
#print axioms CadPegSafety.QRat.add_nonneg
#print axioms CadPegSafety.QRat.add_pos
#print axioms CadPegSafety.QRat.divPos_nonneg
#print axioms CadPegSafety.QRat.add_le_add_right
#print axioms CadPegSafety.QRat.add_le_add_left
#print axioms CadPegSafety.QRat.add_le_add
#print axioms CadPegSafety.QRat.sub_le_iff_le_add
#print axioms CadPegSafety.QRat.le_sub_iff_add_le
#print axioms CadPegSafety.QRat.mul_le_mul_of_nonneg_left
#print axioms CadPegSafety.QRat.mul_le_mul_of_nonneg_right
#print axioms CadPegSafety.QRat.le_of_mul_le_mul_left
#print axioms CadPegSafety.QRat.abs_nonneg
#print axioms CadPegSafety.QRat.le_abs_self
#print axioms CadPegSafety.QRat.neg_le_abs_self
#print axioms CadPegSafety.QRat.abs_le_iff
#print axioms CadPegSafety.QRat.abs_congr
#print axioms CadPegSafety.QRat.abs_neg_eqv
#print axioms CadPegSafety.QRat.abs_sub_comm_eqv
#print axioms CadPegSafety.QRat.abs_add_le
#print axioms CadPegSafety.QRat.min_le_left
#print axioms CadPegSafety.QRat.min_le_right
#print axioms CadPegSafety.QRat.le_min_iff
#print axioms CadPegSafety.QRat.le_max_left
#print axioms CadPegSafety.QRat.le_max_right
#print axioms CadPegSafety.QRat.max_le_iff
#print axioms CadPegSafety.QRat.clamp_ge_lo
#print axioms CadPegSafety.QRat.clamp_le_hi
#print axioms CadPegSafety.QRat.clamp_id_of_mem
#print axioms CadPegSafety.QRat.clamp_idempotent
#print axioms CadPegSafety.QRat.clamp_monotone
#print axioms CadPegSafety.QRat.clamp_nonexpansive
#print axioms CadPegSafety.QRat.clamp_deviation_le_residual
-- Whitney (1982) Two-Point Wedging & Jamming Mechanics (7 theorems)
#print axioms CadPegSafety.PegGeometry.clearanceGap_pos
#print axioms CadPegSafety.PegGeometry.criticalWedgeDepth_pos
#print axioms CadPegSafety.no_self_locking_wedge_above_critical_depth
#print axioms CadPegSafety.self_locking_wedge_witness_at_or_below_critical_depth
#print axioms CadPegSafety.wedging_free_angle_corridor_implies_depth_above_cone
#print axioms CadPegSafety.two_point_sliding_wrench_identity
#print axioms CadPegSafety.whitney_no_jamming_iff_axial_overcomes_friction
-- Residual RL Contact-Force & Jamming Safety Shield + Mutant Refutations (22 theorems)
#print axioms CadPegSafety.ShieldSpec.depth_pos
#print axioms CadPegSafety.ShieldSpec.twoMu_pos
#print axioms CadPegSafety.ShieldSpec.leverArm_pos
#print axioms CadPegSafety.ShieldSpec.jamSlope_pos
#print axioms CadPegSafety.lateralBound_nonneg
#print axioms CadPegSafety.lateralBound_neg_le_self
#print axioms CadPegSafety.momentBounds_ordered
#print axioms CadPegSafety.projectShield_axial_bounds
#print axioms CadPegSafety.projectShield_lateral_wrist_bound
#print axioms CadPegSafety.projectShield_coulomb_cone
#print axioms CadPegSafety.projectShield_moment_wrist_bound
#print axioms CadPegSafety.projectShield_whitney_no_jamming
#print axioms CadPegSafety.projectShield_safe
#print axioms CadPegSafety.shieldResidual_safe
#print axioms CadPegSafety.projectShield_preserves_safe
#print axioms CadPegSafety.projectShield_idempotent
#print axioms CadPegSafety.shieldResidual_zero_preserves_nominal
#print axioms CadPegSafety.projectShield_axial_nonexpansive
#print axioms CadPegSafety.shieldResidual_axial_deviation_bound
#print axioms CadPegSafety.shieldResidual_lateral_deviation_bound_fixed_fz
#print axioms CadPegSafety.naiveBoxClamp_violates_safeWrench
#print axioms CadPegSafety.decoupledConeClamp_violates_whitney_jamming
