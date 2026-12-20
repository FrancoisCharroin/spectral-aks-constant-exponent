import M1SpecAKS

/-!
# Complete Axiom Verification Suite for `M1SpecAKS` (Sprints 1 + 2)

Prints the exact axiom dependencies for EVERY headline public theorem across all modules:
- `ScaleTransfer.lean` (Lemma G3.0 + Decoupled-Budget Shifted Saturated Peeling)
- `Theorem1Core.lean` (Theorems G3-1, G3-2, G3-3)
- `Theorem1.lean` (Adaptive Density Increment `(AC)`, G3-4, G3-5, F3 Core)
- `MasterVarianceLambda2.lean` (Gate 1 Lemmas 2.1–2.5, Prop 2.4, `C_var_cf` checkpoints & asymptote, Theorems 2(2.1) & 2(2.2))
- `PosRankAndWbgStar.lean` (Top-`r` bridges, Theorem 3(1), Prop 3.1 `W_bg^*`, Lemmas G2.1–G2.4, Theorems 3(2A) & 3(2B))

Every output line MUST depend strictly on `[propext, Classical.choice, Quot.sound]`
(zero `sorryAx`, zero custom axioms).
-/

-- ScaleTransfer.lean
#print axioms M1SpecAKS.lemma_g3_0_scale_transfer
#print axioms M1SpecAKS.lemma_g3_0_scale_transfer_ratio
#print axioms M1SpecAKS.decoupled_peeling_halting
#print axioms M1SpecAKS.decoupled_peeling_shift_removal
#print axioms M1SpecAKS.core_extract_decoupled

-- Theorem1Core.lean (Theorems G3-1, G3-2, G3-3)
#print axioms M1SpecAKS.theorem_g3_1_dense_nonasymptotic
#print axioms M1SpecAKS.theorem_g3_1_zero_increment
#print axioms M1SpecAKS.theorem_g3_1_sparse_dichotomy
#print axioms M1SpecAKS.theorem_g3_1_sparse_unconditional
#print axioms M1SpecAKS.theorem_g3_1_beta_half
#print axioms M1SpecAKS.theorem_g3_3_dense_nonasymptotic
#print axioms M1SpecAKS.theorem_g3_3_sparse_dichotomy
#print axioms M1SpecAKS.theorem_g3_3_sparse_unconditional
#print axioms M1SpecAKS.theorem_g3_2_dense_nonasymptotic
#print axioms M1SpecAKS.theorem_g3_2_sparse_dichotomy
#print axioms M1SpecAKS.theorem_g3_2_sparse_unconditional

-- Theorem1.lean (Adaptive DI, G3-4, G3-5, F3 Core)
#print axioms M1SpecAKS.lemma_p3_2_adaptive_density_increment_subset
#print axioms M1SpecAKS.lemma_p3_2_adaptive_density_increment
#print axioms M1SpecAKS.theorem_g3_4_dense_nonasymptotic
#print axioms M1SpecAKS.theorem_g3_4_sparse_unconditional
#print axioms M1SpecAKS.theorem_g3_5_zero_increment_core
#print axioms M1SpecAKS.theorem_g3_5_dense_nonasymptotic
#print axioms M1SpecAKS.theorem_g3_5_sparse_unconditional
#print axioms M1SpecAKS.C_sp_bounds
#print axioms M1SpecAKS.core_extract_f3_from_discrete_cap
#print axioms M1SpecAKS.core_extract_f3_from_all_scale_cap

-- MasterVarianceLambda2.lean (Gate 1 Master Variance & Theorem 2(2))
#print axioms M1SpecAKS.centeredEigenvalueLe_to_eigenvalueLe
#print axioms M1SpecAKS.eigenvalueLe_inducedFinGraph
#print axioms M1SpecAKS.secondEigenvalueLe_inducedFinGraph
#print axioms M1SpecAKS.symm_spectral_decomp
#print axioms M1SpecAKS.card_eigenvalues_gt_le
#print axioms M1SpecAKS.lemma2_1_deg_lower_floor
#print axioms M1SpecAKS.lemma2_1_layer_cake
#print axioms M1SpecAKS.lemma2_2_discrete_master_ineq
#print axioms M1SpecAKS.lemma2_3_tail_bound
#print axioms M1SpecAKS.prop2_4_master_degree_variance
#print axioms M1SpecAKS.C_var_cf_strictAnti
#print axioms M1SpecAKS.C_var_cf_50_lt
#print axioms M1SpecAKS.C_var_cf_120_8_lt
#print axioms M1SpecAKS.C_var_cf_240_lt
#print axioms M1SpecAKS.C_var_cf_440_lt
#print axioms M1SpecAKS.C_var_cf_500_lt
#print axioms M1SpecAKS.C_var_cf_asymptote_lt
#print axioms M1SpecAKS.lemma2_5_perron_alignment
#print axioms M1SpecAKS.theorem2_2_1_dense_upgraded
#print axioms M1SpecAKS.theorem2_2_1_sparse_upgraded
#print axioms M1SpecAKS.theorem2_2_2_dense_f3_baseline
#print axioms M1SpecAKS.theorem2_2_2_sparse_f3_baseline

-- PosRankAndWbgStar.lean (Theorem 3(1), Prop 3.1 W_bg^*, Lemmas G2.1–G2.4, Theorems 3(2A) & 3(2B))
#print axioms M1SpecAKS.eigenvalueLe_to_boundedPosExcessRank
#print axioms M1SpecAKS.centeredEigenvalueLe_to_centeredBoundedPosExcessRank
#print axioms M1SpecAKS.leverage_truncation
#print axioms M1SpecAKS.grid_bucketing_pigeonhole
#print axioms M1SpecAKS.box_centered_spectral_cap
#print axioms M1SpecAKS.theorem3_1_g3_1_core
#print axioms M1SpecAKS.theorem3_1_g3_1_eigenvalueLe
#print axioms M1SpecAKS.theorem3_1_g3_1_centeredEigenvalueLe
#print axioms M1SpecAKS.theorem3_1_g3_2_general_delta0
#print axioms M1SpecAKS.theorem3_1_g3_2_eigenvalueLe
#print axioms M1SpecAKS.theorem3_1_g3_2_centeredEigenvalueLe
#print axioms M1SpecAKS.theorem3_1_g3_2_high_beta_sharpening
#print axioms M1SpecAKS.wbgStarMat_quadForm_rank3
#print axioms M1SpecAKS.wbgStar_captured_at_r2
#print axioms M1SpecAKS.wbgStar_exact_signature_2pos_1neg
#print axioms M1SpecAKS.wbgStarZeroDiag_exact_signature_2pos_1neg
#print axioms M1SpecAKS.lemma_g2_1_spectral_radius
#print axioms M1SpecAKS.lemma_g2_2_paired_box_rebalancing
#print axioms M1SpecAKS.lemma_g2_3_single_box_di_termination
#print axioms M1SpecAKS.lemma_g2_4_cut_vector_cap
#print axioms M1SpecAKS.gate2_steps_1_to_3
#print axioms M1SpecAKS.theorem3_2A_dense_synergy
#print axioms M1SpecAKS.theorem3_2A_sparse_synergy
#print axioms M1SpecAKS.theorem3_2A_dense_synergy_centered
#print axioms M1SpecAKS.theorem3_2A_sparse_synergy_centered
#print axioms M1SpecAKS.theorem3_2B_dense_standalone
#print axioms M1SpecAKS.theorem3_2B_sparse_standalone
#print axioms M1SpecAKS.theorem3_2B_dense_standalone_centered
#print axioms M1SpecAKS.theorem3_2B_sparse_standalone_centered
