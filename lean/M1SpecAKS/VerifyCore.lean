import M1SpecAKS

/-!
# Nuclear Axiom Verification Suite for `M1SpecAKS` Core Theorems

Prints the exact axiom dependencies for EVERY core theorem in `ScaleTransfer.lean` and
`Theorem1Core.lean`. Every output line MUST depend strictly on
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms).
-/

-- ScaleTransfer.lean core theorems
#print axioms M1SpecAKS.lemma_g3_0_scale_transfer
#print axioms M1SpecAKS.lemma_g3_0_scale_transfer_ratio
#print axioms M1SpecAKS.decoupled_peeling_halting
#print axioms M1SpecAKS.decoupled_peeling_shift_removal
#print axioms M1SpecAKS.core_extract_decoupled

-- Theorem1Core.lean: Theorem G3-1 (E_0 = 2)
#print axioms M1SpecAKS.theorem_g3_1_dense_nonasymptotic
#print axioms M1SpecAKS.theorem_g3_1_zero_increment
#print axioms M1SpecAKS.theorem_g3_1_sparse_dichotomy
#print axioms M1SpecAKS.theorem_g3_1_sparse_unconditional
#print axioms M1SpecAKS.theorem_g3_1_beta_half

-- Theorem1Core.lean: Theorem G3-3 (E_0 < 23, Lemma 2.1(3) only)
#print axioms M1SpecAKS.theorem_g3_3_dense_nonasymptotic
#print axioms M1SpecAKS.theorem_g3_3_sparse_dichotomy
#print axioms M1SpecAKS.theorem_g3_3_sparse_unconditional

-- Theorem1Core.lean: Theorem G3-2 (E_0 = 1 + δ, optimal min(β, 1/2) - δ')
#print axioms M1SpecAKS.theorem_g3_2_dense_nonasymptotic
#print axioms M1SpecAKS.theorem_g3_2_sparse_dichotomy
#print axioms M1SpecAKS.theorem_g3_2_sparse_unconditional
