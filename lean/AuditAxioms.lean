/-
  Module 6: AuditAxioms
  Prints axioms for every one of the 63 audited headline theorems across all 5 modules.
  Verified strictly within [propext, Classical.choice, Quot.sound] with 0 sorryAx,
  0 Lean.ofReduceBool, and 0 Lean.trustCompiler.
-/
import RangeSumAlgebra
import CoarseMarginalTower
import TransportAndTruncation
import BlockingLipschitzFloor
import SummabilityObstructions

-- Module 1: RangeSumAlgebra (11 theorems)
#print axioms BlockedRGCauchy.rsum_abs_le
#print axioms BlockedRGCauchy.rsum_split
#print axioms BlockedRGCauchy.rsum_telescope
#print axioms BlockedRGCauchy.abs_sub_le_rsum_steps
#print axioms BlockedRGCauchy.rsum_swap
#print axioms BlockedRGCauchy.rsum_ite_eq
#print axioms BlockedRGCauchy.rsum_partition
#print axioms BlockedRGCauchy.rsum_geom_identity
#print axioms BlockedRGCauchy.lagrange_sum_sq
#print axioms BlockedRGCauchy.cauchy_schwarz_rsum
#print axioms BlockedRGCauchy.sq_rsum_le_nat_mul_rsum_sq

-- Module 2: CoarseMarginalTower (14 theorems)
#print axioms BlockedRGCauchy.expect_push
#print axioms BlockedRGCauchy.push_mass
#print axioms BlockedRGCauchy.push_nonneg
#print axioms BlockedRGCauchy.push_comp
#print axioms BlockedRGCauchy.push_l1_contraction
#print axioms BlockedRGCauchy.expect_diff_le_centered_l1
#print axioms BlockedRGCauchy.expect_diff_le_half_osc_l1
#print axioms BlockedRGCauchy.l1_eq_two_indicator_test
#print axioms BlockedRGCauchy.expect_diff_half_osc_sharp_witness
#print axioms BlockedRGCauchy.RGTower.coarseMarginal_step_le
#print axioms BlockedRGCauchy.RGTower.coarseMarginal_telescope_l1
#print axioms BlockedRGCauchy.RGTower.blocked_observable_cauchy
#print axioms BlockedRGCauchy.coupled_geom_remainder_tail
#print axioms BlockedRGCauchy.RGTower.coarseMarginal_l1_attained_by_unit_observable

-- Module 3: TransportAndTruncation (12 theorems)
#print axioms BlockedRGCauchy.condWeight_mass
#print axioms BlockedRGCauchy.condWeight_nonneg
#print axioms BlockedRGCauchy.truncation_error_identity
#print axioms BlockedRGCauchy.truncation_error_le_osc
#print axioms BlockedRGCauchy.l1_uncond_cond_eq
#print axioms BlockedRGCauchy.truncation_sharp_witness
#print axioms BlockedRGCauchy.coupling_transport_bound
#print axioms BlockedRGCauchy.pushed_coupling_transport_bound
#print axioms BlockedRGCauchy.boltzmann_tilt_cov_identity
#print axioms BlockedRGCauchy.discrete_duhamel_telescope
#print axioms BlockedRGCauchy.convex_interp_step_identity
#print axioms BlockedRGCauchy.rg_step_two_channel_bound

-- Module 4: BlockingLipschitzFloor (13 theorems)
#print axioms BlockedRGCauchy.flat_preserving_lip_ge_one
#print axioms BlockedRGCauchy.scaled_metric_lip_floor
#print axioms BlockedRGCauchy.iterated_blocking_flat_floor
#print axioms BlockedRGCauchy.pair_average_sup_lip_exact
#print axioms BlockedRGCauchy.abelian_path_product_sup_lip_exact
#print axioms BlockedRGCauchy.total_influence_conservation
#print axioms BlockedRGCauchy.sum_sq_influence_floor
#print axioms BlockedRGCauchy.uniform_average_attains_influence_floors
#print axioms BlockedRGCauchy.max_block_obstruction
#print axioms BlockedRGCauchy.quadratic_observable_lip_growth
#print axioms BlockedRGCauchy.volume_factor_4d_blowup
#print axioms BlockedRGCauchy.volume_factor_l2_root_exact_cancellation
#print axioms BlockedRGCauchy.volume_factor_contraction_threshold

-- Module 5: SummabilityObstructions (13 theorems)
#print axioms BlockedRGCauchy.triadic_reciprocal_block_lower
#print axioms BlockedRGCauchy.triadic_iterated_divergence
#print axioms BlockedRGCauchy.geometric_blocking_rescues_reciprocal
#print axioms BlockedRGCauchy.fsqrt_block_sequence_sums
#print axioms BlockedRGCauchy.fsqrt_seq_pos_antitone
#print axioms BlockedRGCauchy.cauchy_schwarz_l1_l2_ceiling
#print axioms BlockedRGCauchy.coupled_multiscale_cauchy_criterion
#print axioms BlockedRGCauchy.coherent_block_mean_invariance
#print axioms BlockedRGCauchy.locked_two_point_realizes_mean
#print axioms BlockedRGCauchy.coherent_zigzag_boundary_alternation
#print axioms BlockedRGCauchy.coherent_zigzag_non_cauchy
#print axioms BlockedRGCauchy.v1_remark_5_3_exponent_refutation
#print axioms BlockedRGCauchy.fsqrt_amplitude_halving_penalty
