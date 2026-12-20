import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import M1SpecAKS.ShiftedBW2

/-!
# Box-QP Polytope, First-Principles KKT, and Universal Concave Peeling Descent

Core variational primitives for one-sided spectral saturated peeling on `W_sh = A - λ_+ I_m`:
- Constant-mass box polytope `boxPolytope U α` and concave quadratic energy `F_sh`.
- Compactness (`boxPolytope_isCompact`) and global maximizer existence (`exists_maximizer_F_sh`).
- Uniform test vector (`uniformVec_mem_boxPolytope`, `F_sh_uniform_eq`).
- First-principles directional-derivative KKT (`kkt_optimality`) with canonical threshold
  `μ = min_{I_{>0}} d_i`, strict saturation `d_i > μ → w_i = 1`, and excess identity.
- Universal concave linear descent (`concave_peeling_descent`).
- General Case A halted floor (`peeling_caseA_halted_floor_general`) and one-step Case A
  exponential decay (`peeling_caseA_step_decay_general`).
-/

open Finset BigOperators

namespace M1SpecAKS

section PolytopeAndKKT

variable {m : ℕ}

/-- Constant-mass box polytope `P(U, α) = {w ∈ [0,1]^m : supp(w) ⊆ U, ∑ w_i = α m}`. -/
def boxPolytope (U : Finset (Fin m)) (α : ℝ) : Set (Fin m → ℝ) :=
  {w | (∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) ∧
       (∀ i : Fin m, i ∉ U → w i = 0) ∧
       (∑ i : Fin m, w i) = α * (m : ℝ)}

/-- Shifted concave quadratic energy `F_sh(w) = (1 / (2 m^2)) wᵀ W_sh w`. -/
noncomputable def F_sh (A : Fin m → Fin m → ℝ) (lam_plus : ℝ) (w : Fin m → ℝ) : ℝ :=
  quadForm (shiftedMat A lam_plus) w / (2 * (m : ℝ) ^ 2)

/-- `boxPolytope U α` is compact (closed subset of `[0,1]^m`). -/
lemma boxPolytope_isCompact (U : Finset (Fin m)) (α : ℝ) :
    IsCompact (boxPolytope U α) := by
  have hcube : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : boxPolytope U α ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    exact hw.1 i
  have hclosed1 : IsClosed {w : Fin m → ℝ | ∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1} := by
    have : {w : Fin m → ℝ | ∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1} =
        ⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i ∧ w i ≤ 1} := by ext w; simp
    rw [this]
    refine isClosed_iInter (fun i => ?_)
    exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  have hclosed2 : IsClosed {w : Fin m → ℝ | ∀ i : Fin m, i ∉ U → w i = 0} := by
    have : {w : Fin m → ℝ | ∀ i : Fin m, i ∉ U → w i = 0} =
        ⋂ i : Fin m, ⋂ _ : i ∉ U, {w : Fin m → ℝ | w i = 0} := by ext w; simp
    rw [this]
    exact isClosed_iInter (fun i => isClosed_iInter (fun _ =>
      isClosed_eq (continuous_apply i) continuous_const))
  have hclosed3 : IsClosed {w : Fin m → ℝ | (∑ i : Fin m, w i) = α * (m : ℝ)} :=
    isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)) continuous_const
  have hclosed : IsClosed (boxPolytope U α) := by
    have hEq : boxPolytope U α =
        ({w : Fin m → ℝ | ∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1} ∩
         {w : Fin m → ℝ | ∀ i : Fin m, i ∉ U → w i = 0}) ∩
        {w : Fin m → ℝ | (∑ i : Fin m, w i) = α * (m : ℝ)} := by
      ext w; simp only [boxPolytope, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [hEq]
    exact (hclosed1.inter hclosed2).inter hclosed3
  exact hcube.of_isClosed_subset hclosed hsub

/-- Uniform vector `(α m / |U|) 1_U` lies in `boxPolytope U α`. -/
lemma uniformVec_mem_boxPolytope (U : Finset (Fin m)) (α : ℝ)
    (hα : 0 ≤ α) (hU_pos : 0 < U.card) (hU : α * (m : ℝ) ≤ (U.card : ℝ)) :
    (fun i : Fin m => if i ∈ U then α * (m : ℝ) / (U.card : ℝ) else 0) ∈ boxPolytope U α := by
  classical
  have hUpos_r : (0 : ℝ) < (U.card : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · exact ⟨div_nonneg (mul_nonneg hα (Nat.cast_nonneg _)) hUpos_r.le,
             (div_le_one hUpos_r).mpr hU⟩
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro i hi; simp [hi]
  · have hsum : ∑ i : Fin m, (if i ∈ U then α * (m : ℝ) / (U.card : ℝ) else 0) =
        ∑ _i ∈ U, (α * (m : ℝ) / (U.card : ℝ)) := by
      rw [← Finset.sum_filter (p := fun i => i ∈ U)]; simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    field_simp [hUpos_r.ne']

/-- `boxPolytope U α` is nonempty whenever `0 ≤ α`, `0 < |U|`, and `α m ≤ |U|`. -/
lemma boxPolytope_nonempty (U : Finset (Fin m)) (α : ℝ) (hα : 0 ≤ α)
    (hU_pos : 0 < U.card) (hU : α * (m : ℝ) ≤ (U.card : ℝ)) :
    (boxPolytope U α).Nonempty :=
  ⟨_, uniformVec_mem_boxPolytope U α hα hU_pos hU⟩

/-- Evaluation of `F_sh` on the uniform vector `(α m / |U|) 1_U` equals `(1/2) α^2 d_sh(U)`. -/
lemma F_sh_uniform_eq (A : Fin m → Fin m → ℝ) (lam_plus α : ℝ)
    (U : Finset (Fin m)) (hm : 0 < m) (hU_pos : 0 < U.card) :
    let v : Fin m → ℝ := fun i => if i ∈ U then α * (m : ℝ) / (U.card : ℝ) else 0
    F_sh A lam_plus v = (1 / 2) * α ^ 2 * shiftedDensity A lam_plus U := by
  classical
  intro v
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by positivity
  set c : ℝ := α * (m : ℝ) / (U.card : ℝ)
  have hq : quadForm (shiftedMat A lam_plus) v =
      c ^ 2 * ∑ i ∈ U, ∑ j ∈ U, shiftedMat A lam_plus i j := by
    unfold quadForm
    have houter : ∀ i : Fin m,
        (∑ j : Fin m, v i * shiftedMat A lam_plus i j * v j) =
        if i ∈ U then c ^ 2 * ∑ j ∈ U, shiftedMat A lam_plus i j else 0 := by
      intro i
      by_cases hi : i ∈ U
      · simp only [hi, ↓reduceIte]
        have hinner : ∀ j : Fin m,
            v i * shiftedMat A lam_plus i j * v j =
            if j ∈ U then c ^ 2 * shiftedMat A lam_plus i j else 0 := by
          intro j; dsimp [v, c]
          by_cases hj : j ∈ U
          · simp [hi, hj]; ring
          · simp [hi, hj]
        simp_rw [hinner]
        rw [← Finset.sum_filter (p := fun j => j ∈ U)]
        simp [Finset.mul_sum]
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero (fun j _ => by simp [v, hi])
    simp_rw [houter]
    rw [← Finset.sum_filter (p := fun i => i ∈ U)]
    simp [Finset.mul_sum]
  unfold F_sh shiftedDensity
  rw [hq]
  dsimp [c]
  field_simp

/-- `F_sh` is continuous on `Fin m → ℝ`. -/
lemma continuous_F_sh (A : Fin m → Fin m → ℝ) (lam_plus : ℝ) :
    Continuous (F_sh A lam_plus) := by
  unfold F_sh quadForm
  refine Continuous.div_const ?_ _
  refine continuous_finsetSum Finset.univ (fun i _ => ?_)
  refine continuous_finsetSum Finset.univ (fun j _ => ?_)
  exact ((continuous_apply i).mul continuous_const).mul (continuous_apply j)

/-- Existence of a global maximizer of `F_sh` on `boxPolytope U α`. -/
lemma exists_maximizer_F_sh (A : Fin m → Fin m → ℝ) (lam_plus : ℝ)
    (U : Finset (Fin m)) (α : ℝ) (hα : 0 ≤ α)
    (hU_pos : 0 < U.card) (hU : α * (m : ℝ) ≤ (U.card : ℝ)) :
    ∃ w ∈ boxPolytope U α, IsMaxOn (F_sh A lam_plus) (boxPolytope U α) w :=
  (boxPolytope_isCompact U α).exists_isMaxOn (boxPolytope_nonempty U α hα hU_pos hU)
    (continuous_F_sh A lam_plus).continuousOn

/-- Exact quadratic expansion `(w')ᵀ W w' - wᵀ W w = 2 ∑_i (W w)_i (w'_i - w_i) + (w'-w)ᵀ W (w'-w)`. -/
lemma quadForm_sub_eq (W : Fin m → Fin m → ℝ) (hWsymm : IsSymmMat W) (w w' : Fin m → ℝ) :
    quadForm W w' - quadForm W w =
      2 * (∑ i : Fin m, matVec W w i * (w' i - w i)) +
      quadForm W (fun i => w' i - w i) := by
  unfold quadForm matVec
  have h1 : ∀ i : Fin m,
      (∑ j : Fin m, w' i * W i j * w' j) - (∑ j : Fin m, w i * W i j * w j) =
      (∑ j : Fin m, (w' i - w i) * W i j * w j) +
      (∑ j : Fin m, w i * W i j * (w' j - w j)) +
      (∑ j : Fin m, (w' i - w i) * W i j * (w' j - w j)) := by
    intro i
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => h1 i),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcross : (∑ i : Fin m, ∑ j : Fin m, w i * W i j * (w' j - w j)) =
      ∑ i : Fin m, ∑ j : Fin m, (w' i - w i) * W i j * w j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hWsymm j i]; ring
  have hlin : (∑ i : Fin m, ∑ j : Fin m, (w' i - w i) * W i j * w j) =
      ∑ i : Fin m, (∑ j : Fin m, W i j * w j) * (w' i - w i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hcross, hlin]; ring

/-- Concavity inequality for `F_sh` on equal-mass vectors under `OneSidedSpectralBound A lam_plus`. -/
lemma F_sh_concavity (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (lam_plus : ℝ)
    (hspec : OneSidedSpectralBound A lam_plus) (hm : 0 < m)
    (w w' : Fin m → ℝ) (hmass : ∑ i : Fin m, w' i = ∑ i : Fin m, w i) :
    F_sh A lam_plus w' - F_sh A lam_plus w ≤
      (∑ i : Fin m, (matVec (shiftedMat A lam_plus) w i / (m : ℝ)) * (w' i - w i)) / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  set W := shiftedMat A lam_plus
  have hWsymm : IsSymmMat W := shiftedMat_symm A lam_plus hAsymm
  have hu_orth : ∑ i : Fin m, (w' i - w i) = 0 := by
    rw [Finset.sum_sub_distrib, hmass, sub_self]
  have hu_nonpos : quadForm W (fun i => w' i - w i) ≤ 0 :=
    quadForm_shiftedMat_nonpos_on_orth A lam_plus hspec _ hu_orth
  have hexp := quadForm_sub_eq W hWsymm w w'
  have hnum : quadForm W w' - quadForm W w ≤ 2 * ∑ i : Fin m, matVec W w i * (w' i - w i) := by
    linarith
  unfold F_sh
  rw [← sub_div]
  have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2)
  have hrhs : (2 * ∑ i : Fin m, matVec W w i * (w' i - w i)) / (2 * (m : ℝ) ^ 2) =
      (∑ i : Fin m, (matVec W w i / (m : ℝ)) * (w' i - w i)) / (m : ℝ) := by
    have hpull : (∑ i : Fin m, (matVec W w i / (m : ℝ)) * (w' i - w i)) =
        (∑ i : Fin m, matVec W w i * (w' i - w i)) / (m : ℝ) := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hpull]; field_simp
  linarith

/-- **First-Principles Directional-Derivative KKT on `P(U, α)`.**
For any global maximizer `w` of `F_sh` on `P(U, α)` with `0 < α m < |U|`, define normalized
shifted degrees `d_i = (W_sh w)_i / m` and canonical threshold `μ = min_{i ∈ U, w_i > 0} d_i`.
Then `w_i > 0 → d_i ≥ μ`, `w_j < 1 → d_j ≤ μ`, strict saturation `d_i > μ → w_i = 1`,
`|T| ≤ α m`, and excess identity `(1/m) ∑_{i ∈ T} (d_i - μ) = 2 F_sh(w) - α μ`. -/
lemma kkt_optimality (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (lam_plus : ℝ)
    (hm : 0 < m) (U : Finset (Fin m)) (α : ℝ) (hα_pos : 0 < α)
    (_hU_gt : α * (m : ℝ) < (U.card : ℝ))
    (w : Fin m → ℝ) (hw : w ∈ boxPolytope U α)
    (hmax : IsMaxOn (F_sh A lam_plus) (boxPolytope U α) w) :
    let d : Fin m → ℝ := fun i => matVec (shiftedMat A lam_plus) w i / (m : ℝ)
    ∃ μ : ℝ,
      (∀ i ∈ U, 0 < w i → μ ≤ d i) ∧
      (∀ j ∈ U, w j < 1 → d j ≤ μ) ∧
      (∀ i ∈ U, μ < d i → w i = 1) ∧
      (((U.filter (fun i => μ < d i)).card : ℝ) ≤ α * (m : ℝ)) ∧
      ((∑ i ∈ U.filter (fun i => μ < d i), (d i - μ)) / (m : ℝ) =
        2 * F_sh A lam_plus w - α * μ) := by
  classical
  intro d
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  set W := shiftedMat A lam_plus
  have hWsymm : IsSymmMat W := shiftedMat_symm A lam_plus hAsymm
  have hw_sumU : ∑ i ∈ U, w i = α * (m : ℝ) := by
    have hsplit : ∑ i : Fin m, w i = (∑ i ∈ U, w i) + (∑ i ∈ Finset.univ \ U, w i) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    have hzero : ∑ i ∈ Finset.univ \ U, w i = 0 :=
      Finset.sum_eq_zero (fun i hi => hw.2.1 i (Finset.mem_sdiff.mp hi).2)
    linarith [hw.2.2]
  let I_pos : Finset (Fin m) := U.filter (fun i => 0 < w i)
  have hI_pos_ne : I_pos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ i ∈ U, w i = 0 := by
      intro i hi
      have hnot : i ∉ I_pos := by rw [hemp]; exact Finset.notMem_empty i
      have hle : ¬ 0 < w i := fun hpos => hnot (Finset.mem_filter.mpr ⟨hi, hpos⟩)
      linarith [(hw.1 i).1]
    have hsum0 : ∑ i ∈ U, w i = 0 := Finset.sum_eq_zero hall0
    have hαm : 0 < α * (m : ℝ) := mul_pos hα_pos hmpos
    linarith
  have hdir : ∀ i ∈ I_pos, ∀ j ∈ U, w j < 1 → d j ≤ d i := by
    intro i hi j hj hwj_lt
    rcases Finset.mem_filter.mp hi with ⟨hiU, hwi_pos⟩
    by_cases hij : i = j
    · subst hij; exact le_refl _
    · by_contra hgt
      push Not at hgt
      let u : Fin m → ℝ := fun k => (if k = j then 1 else 0) - (if k = i then 1 else 0)
      set c_ij : ℝ := quadForm W u
      set t : ℝ := min (min (w i) (1 - w j)) ((m : ℝ) * (d j - d i) / (|c_ij| + 1))
      have ht_pos : 0 < t := by
        refine lt_min (lt_min hwi_pos (by linarith)) ?_
        have hnum : 0 < (m : ℝ) * (d j - d i) := mul_pos hmpos (by linarith)
        have hden : 0 < |c_ij| + 1 := by positivity
        exact div_pos hnum hden
      have ht_le_wi : t ≤ w i := le_trans (min_le_left _ _) (min_le_left _ _)
      have ht_le_1wj : t ≤ 1 - w j := le_trans (min_le_left _ _) (min_le_right _ _)
      have ht_le_quad : t ≤ (m : ℝ) * (d j - d i) / (|c_ij| + 1) := min_le_right _ _
      let wt : Fin m → ℝ := fun k => w k + t * u k
      have hwt_mem : wt ∈ boxPolytope U α := by
        refine ⟨?_, ?_, ?_⟩
        · intro k
          by_cases hkj : k = j
          · have hji : j ≠ i := Ne.symm hij
            have hval : wt k = w j + t := by rw [hkj]; simp [wt, u, hji]
            rw [hval]; exact ⟨by linarith [(hw.1 j).1], by linarith⟩
          · by_cases hki : k = i
            · have hval : wt k = w i - t := by rw [hki]; simp [wt, u, hij]; ring
              rw [hval]; exact ⟨by linarith, by linarith [(hw.1 i).2]⟩
            · have hval : wt k = w k := by simp [wt, u, hkj, hki]
              rw [hval]; exact hw.1 k
        · intro k hk
          have hkj : k ≠ j := fun h => hk (h ▸ hj)
          have hki : k ≠ i := fun h => hk (h ▸ hiU)
          simp [wt, u, hkj, hki, hw.2.1 k hk]
        · have hsum_u : ∑ k : Fin m, u k = 0 := by
            simp [u, Finset.sum_sub_distrib]
          calc ∑ k : Fin m, wt k = (∑ k : Fin m, w k) + t * ∑ k : Fin m, u k := by
                simp only [wt, Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = α * (m : ℝ) := by rw [hsum_u, hw.2.2]; ring
      have hopt : F_sh A lam_plus wt ≤ F_sh A lam_plus w := hmax hwt_mem
      have hexp := quadForm_sub_eq W hWsymm w wt
      have hdiff : (fun k => wt k - w k) = fun k => t * u k := by
        funext k; simp [wt]
      have hlin : ∑ k : Fin m, matVec W w k * (wt k - w k) =
          t * (m : ℝ) * (d j - d i) := by
        have hterm : ∀ k : Fin m, matVec W w k * (wt k - w k) =
            t * (if k = j then matVec W w j else 0) - t * (if k = i then matVec W w i else 0) := by
          intro k
          have hsub : wt k - w k = t * u k := by simp [wt]
          rw [hsub]
          dsimp [u]
          by_cases hkj : k = j
          · subst hkj; simp [Ne.symm hij]; ring
          · by_cases hki : k = i
            · subst hki; simp [hij]; ring
            · simp [hkj, hki]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp [d, W]
        field_simp
      have hquad_u : quadForm W (fun k => wt k - w k) = t ^ 2 * c_ij := by
        rw [hdiff]
        unfold c_ij quadForm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => by ring)
      have hnonpos : 2 * (t * (m : ℝ) * (d j - d i)) + t ^ 2 * c_ij ≤ 0 := by
        have hF : quadForm W wt - quadForm W w ≤ 0 := by
          unfold F_sh at hopt
          have hden : 0 < 2 * (m : ℝ) ^ 2 := by positivity
          have : quadForm W wt ≤ quadForm W w := (div_le_div_iff_of_pos_right hden).mp hopt
          linarith
        linarith [hexp, hlin, hquad_u]
      have hdiv_t : 2 * (m : ℝ) * (d j - d i) + t * c_ij ≤ 0 := by
        nlinarith
      have htc_bound : t * |c_ij| ≤ (m : ℝ) * (d j - d i) := by
        have h1 : t * (|c_ij| + 1) ≤ (m : ℝ) * (d j - d i) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < |c_ij| + 1)).mp ht_le_quad
        nlinarith
      have hneg : -(t * |c_ij|) ≤ t * c_ij := by
        have := neg_abs_le c_ij
        nlinarith
      have hstrict : 0 < (m : ℝ) * (d j - d i) := mul_pos hmpos (by linarith)
      linarith
  let img := I_pos.image d
  have himg_ne : img.Nonempty := hI_pos_ne.image d
  let μ : ℝ := img.min' himg_ne
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hiU hwi
    exact Finset.min'_le img (d i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiU, hwi⟩, rfl⟩)
  · intro j hjU hwj
    have hmem : μ ∈ img := Finset.min'_mem img himg_ne
    rcases Finset.mem_image.mp hmem with ⟨i, hiI, hdi⟩
    rw [← hdi]
    exact hdir i hiI j hjU hwj
  · intro i hiU hdi
    by_contra hne
    have hwlt : w i < 1 := lt_of_le_of_ne (hw.1 i).2 hne
    have hmem : μ ∈ img := Finset.min'_mem img himg_ne
    rcases Finset.mem_image.mp hmem with ⟨k, hkI, hdk⟩
    have hle := hdir k hkI i hiU hwlt
    linarith
  · let T := U.filter (fun i => μ < d i)
    have hT_sub : T ⊆ U := Finset.filter_subset _ U
    have hT_one : ∀ i ∈ T, w i = 1 := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiU, hdi⟩
      by_contra hne
      have hwlt : w i < 1 := lt_of_le_of_ne (hw.1 i).2 hne
      have hmem : μ ∈ img := Finset.min'_mem img himg_ne
      rcases Finset.mem_image.mp hmem with ⟨k, hkI, hdk⟩
      linarith [hdir k hkI i hiU hwlt]
    calc (T.card : ℝ) = ∑ i ∈ T, (1 : ℝ) := by simp
      _ = ∑ i ∈ T, w i := Finset.sum_congr rfl (fun i hi => (hT_one i hi).symm)
      _ ≤ ∑ i ∈ U, w i := Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun i _ _ => (hw.1 i).1)
      _ = α * (m : ℝ) := hw_sumU
  · let T := U.filter (fun i => μ < d i)
    have hterm_eq : ∀ i ∈ U, w i * (d i - μ) = if i ∈ T then d i - μ else 0 := by
      intro i hiU
      by_cases hgt : μ < d i
      · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hiU, hgt⟩
        have hwi1 : w i = 1 := by
          by_contra hne
          have hwlt : w i < 1 := lt_of_le_of_ne (hw.1 i).2 hne
          have hmem : μ ∈ img := Finset.min'_mem img himg_ne
          rcases Finset.mem_image.mp hmem with ⟨k, hkI, hdk⟩
          linarith [hdir k hkI i hiU hwlt]
        simp [hiT, hwi1]
      · have hiT : i ∉ T := fun h => hgt (Finset.mem_filter.mp h).2
        simp only [hiT, ↓reduceIte]
        rcases (hw.1 i).1.eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul]
        · have hge : μ ≤ d i :=
            Finset.min'_le img (d i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiU, hpos⟩, rfl⟩)
          have heq : d i = μ := le_antisymm (not_lt.mp hgt) hge
          rw [heq, sub_self, mul_zero]
    have hsumT : ∑ i ∈ T, (d i - μ) = ∑ i ∈ U, w i * (d i - μ) := by
      rw [Finset.sum_congr rfl hterm_eq]
      rw [← Finset.sum_filter (p := fun i => i ∈ T)]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp [T]
    have hsum_all : ∑ i ∈ U, w i * d i = ∑ i : Fin m, w i * d i := by
      have hsplit : ∑ i : Fin m, w i * d i =
          (∑ i ∈ U, w i * d i) + (∑ i ∈ Finset.univ \ U, w i * d i) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
      have hzero : ∑ i ∈ Finset.univ \ U, w i * d i = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hw.2.1 i (Finset.mem_sdiff.mp hi).2, zero_mul])
      linarith
    have hquad_d : (∑ i : Fin m, w i * d i) / (m : ℝ) = 2 * F_sh A lam_plus w := by
      have h1 : ∑ i : Fin m, w i * d i = quadForm W w / (m : ℝ) := by
        rw [quadForm_eq_sum_matVec, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => by dsimp [d, W]; ring)
      rw [h1]
      unfold F_sh; dsimp [W]
      field_simp
    rw [hsumT]
    have hexpand : ∑ i ∈ U, w i * (d i - μ) = (∑ i ∈ U, w i * d i) - μ * (∑ i ∈ U, w i) := by
      have : ∀ i ∈ U, w i * (d i - μ) = w i * d i - μ * w i := fun i _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexpand, hsum_all, hw_sumU, sub_div, hquad_d]
    have h2 : μ * (α * (m : ℝ)) / (m : ℝ) = α * μ := by field_simp
    linarith

/-- **Universal Concave Linear Descent.**
For ANY subset `S_peel ⊆ T = {i ∈ U : d_i > μ}` of saturated vertices, any `w' ∈ P(U \ S_peel, α)`
satisfies `F_sh(w) - F_sh(w') ≥ (1/m) ∑_{i ∈ S_peel} (d_i - μ)`. -/
lemma concave_peeling_descent (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (lam_plus : ℝ)
    (hspec : OneSidedSpectralBound A lam_plus) (hm : 0 < m)
    (U S_peel : Finset (Fin m)) (α μ : ℝ)
    (w : Fin m → ℝ) (hw : w ∈ boxPolytope U α)
    (hkkt_pos : ∀ i ∈ U, 0 < w i → μ ≤ matVec (shiftedMat A lam_plus) w i / (m : ℝ))
    (hkkt_sat : ∀ i ∈ U, μ < matVec (shiftedMat A lam_plus) w i / (m : ℝ) → w i = 1)
    (hSpeel_sub : S_peel ⊆ U.filter (fun i => μ < matVec (shiftedMat A lam_plus) w i / (m : ℝ)))
    (w' : Fin m → ℝ) (hw' : w' ∈ boxPolytope (U \ S_peel) α) :
    let d : Fin m → ℝ := fun i => matVec (shiftedMat A lam_plus) w i / (m : ℝ)
    F_sh A lam_plus w - F_sh A lam_plus w' ≥ (∑ i ∈ S_peel, (d i - μ)) / (m : ℝ) := by
  intro d
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hconc := F_sh_concavity A hAsymm lam_plus hspec hm w w' (by rw [hw'.2.2, hw.2.2])
  have hshift : (∑ i : Fin m, d i * (w' i - w i)) = ∑ i : Fin m, (d i - μ) * (w' i - w i) := by
    have h0 : ∑ i : Fin m, μ * (w' i - w i) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hw'.2.2, hw.2.2, sub_self, mul_zero]
    have hsplit : ∀ i : Fin m, (d i - μ) * (w' i - w i) = d i * (w' i - w i) - μ * (w' i - w i) :=
      fun i => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    linarith
  have hU_only : (∑ i : Fin m, (d i - μ) * (w' i - w i)) = ∑ i ∈ U, (d i - μ) * (w' i - w i) := by
    have hsplit : (∑ i : Fin m, (d i - μ) * (w' i - w i)) =
        (∑ i ∈ U, (d i - μ) * (w' i - w i)) + (∑ i ∈ Finset.univ \ U, (d i - μ) * (w' i - w i)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    have hzero : ∑ i ∈ Finset.univ \ U, (d i - μ) * (w' i - w i) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hiU : i ∉ U := (Finset.mem_sdiff.mp hi).2
      have hiUS : i ∉ U \ S_peel := fun h => hiU (Finset.mem_sdiff.mp h).1
      rw [hw.2.1 i hiU, hw'.2.1 i hiUS, sub_self, mul_zero]
    linarith
  have hSpeel_U : S_peel ⊆ U := Finset.Subset.trans hSpeel_sub (Finset.filter_subset _ U)
  have hsplitU : (∑ i ∈ U, (d i - μ) * (w' i - w i)) =
      (∑ i ∈ S_peel, (d i - μ) * (w' i - w i)) + (∑ i ∈ U \ S_peel, (d i - μ) * (w' i - w i)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSpeel_U]
  have hS_part : ∑ i ∈ S_peel, (d i - μ) * (w' i - w i) = -(∑ i ∈ S_peel, (d i - μ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hiF := Finset.mem_filter.mp (hSpeel_sub hi)
    have hwi1 : w i = 1 := hkkt_sat i hiF.1 hiF.2
    have hwi'0 : w' i = 0 := hw'.2.1 i (fun h => (Finset.mem_sdiff.mp h).2 hi)
    rw [hwi1, hwi'0]; ring
  have hrest_nonpos : ∑ i ∈ U \ S_peel, (d i - μ) * (w' i - w i) ≤ 0 := by
    refine Finset.sum_nonpos (fun i hi => ?_)
    have hiU : i ∈ U := (Finset.mem_sdiff.mp hi).1
    rcases lt_trichotomy (d i) μ with hlt | heq | hgt
    · have hwi0 : w i = 0 := by
        rcases (hw.1 i).1.eq_or_lt with h0 | hpos
        · exact h0.symm
        · exfalso; linarith [hkkt_pos i hiU hpos]
      rw [hwi0, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hw'.1 i).1
    · rw [heq, sub_self, zero_mul]
    · have hwi1 : w i = 1 := hkkt_sat i hiU hgt
      rw [hwi1]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [(hw'.1 i).2])
  have hsum_le : ∑ i : Fin m, d i * (w' i - w i) ≤ -(∑ i ∈ S_peel, (d i - μ)) := by
    linarith [hshift, hU_only, hsplitU, hS_part, hrest_nonpos]
  have hdiv := div_le_div_of_nonneg_right hsum_le hmpos.le
  rw [neg_div] at hdiv
  linarith

/-- General Case A halted degree floor: if `d_sh(U) > c_lb * ρ'`, `F_sh w ≥ (1/2) α^2 d_sh(U)`,
and `d_i ≤ (1 + ε') μ` on `{w_i > 0}`, then `(c_lb / (1 + ε')) * α * ρ' * m < m * μ`. -/
lemma peeling_caseA_halted_floor_general (hm_pos : 0 < m)
    (A : Fin m → Fin m → ℝ) (lam_plus ε' α ρ' c_lb μ : ℝ)
    (hε'_pos : 0 < ε') (hα_pos : 0 < α) (_hρ'_pos : 0 < ρ')
    (U : Finset (Fin m)) (w : Fin m → ℝ) (hw : w ∈ boxPolytope U α)
    (hdU_lb : c_lb * ρ' < shiftedDensity A lam_plus U)
    (hH_lb : (1 / 2) * α ^ 2 * shiftedDensity A lam_plus U ≤ F_sh A lam_plus w)
    (hall_ub : ∀ i ∈ U, 0 < w i → matVec (shiftedMat A lam_plus) w i / (m : ℝ) ≤ (1 + ε') * μ) :
    (c_lb / (1 + ε')) * α * ρ' * (m : ℝ) < (m : ℝ) * μ := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have h1e_pos : 0 < 1 + ε' := by linarith
  let d : Fin m → ℝ := fun i => matVec (shiftedMat A lam_plus) w i / (m : ℝ)
  have hsum_wd : ∑ i : Fin m, w i * d i ≤ (1 + ε') * μ * (α * (m : ℝ)) := by
    have hle_i : ∀ i : Fin m, w i * d i ≤ w i * ((1 + ε') * μ) := by
      intro i
      by_cases hiU : i ∈ U
      · rcases (hw.1 i).1.eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (hall_ub i hiU hpos) hpos.le
      · rw [hw.2.1 i hiU]; simp
    calc ∑ i : Fin m, w i * d i
        ≤ ∑ i : Fin m, w i * ((1 + ε') * μ) := Finset.sum_le_sum (fun i _ => hle_i i)
      _ = (∑ i : Fin m, w i) * ((1 + ε') * μ) := (Finset.sum_mul _ _ _).symm
      _ = (1 + ε') * μ * (α * (m : ℝ)) := by rw [hw.2.2]; ring
  have hquad_d : (∑ i : Fin m, w i * d i) / (m : ℝ) = 2 * F_sh A lam_plus w := by
    have h1 : ∑ i : Fin m, w i * d i = quadForm (shiftedMat A lam_plus) w / (m : ℝ) := by
      rw [quadForm_eq_sum_matVec, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by dsimp [d]; ring)
    rw [h1]; unfold F_sh; field_simp
  have h2H_le : 2 * F_sh A lam_plus w ≤ (1 + ε') * μ * α := by
    have hdiv := div_le_div_of_nonneg_right hsum_wd hm_r.le
    rw [hquad_d] at hdiv
    have hrhs : (1 + ε') * μ * (α * (m : ℝ)) / (m : ℝ) = (1 + ε') * μ * α := by field_simp
    linarith
  have hαd_le : α * shiftedDensity A lam_plus U ≤ (1 + ε') * μ := by
    have h1 : α ^ 2 * shiftedDensity A lam_plus U ≤ 2 * F_sh A lam_plus w := by linarith
    have h2 : α * (α * shiftedDensity A lam_plus U) ≤ α * ((1 + ε') * μ) := by linarith
    exact le_of_mul_le_mul_left h2 hα_pos
  have hstrict : α * (c_lb * ρ') < (1 + ε') * μ :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hdU_lb hα_pos) hαd_le
  have hμ_lb : (c_lb / (1 + ε')) * α * ρ' < μ := by
    rw [show (c_lb / (1 + ε')) * α * ρ' = (α * (c_lb * ρ')) / (1 + ε') by ring]
    exact (div_lt_iff₀ h1e_pos).mpr (by linarith)
  have := mul_lt_mul_of_pos_right hμ_lb hm_r
  linarith

/-- General Case A one-step exponential decay with arbitrary initial constant `C_init`. -/
lemma peeling_caseA_step_decay_general (hm_pos : 0 < m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (lam_plus : ℝ)
    (hspec : OneSidedSpectralBound A lam_plus)
    {ε' C_init α ρ' μ D t : ℝ} (hε'_pos : 0 < ε') (hα_pos : 0 < α) (ht_pos : 0 < t)
    (U Tplus : Finset (Fin m)) (w : Fin m → ℝ) (hw : w ∈ boxPolytope U α)
    (hH_pos : 0 < F_sh A lam_plus w)
    (hH_ub : F_sh A lam_plus w ≤ (1 / 2) * α ^ 2 * C_init * ρ' * Real.exp (-ε' * D / α))
    (hcaseA : (1 / 2) * (2 * F_sh A lam_plus w / α) ≤ μ)
    (hkkt_pos : ∀ i ∈ U, 0 < w i → μ ≤ matVec (shiftedMat A lam_plus) w i / (m : ℝ))
    (hkkt_sat : ∀ i ∈ U, μ < matVec (shiftedMat A lam_plus) w i / (m : ℝ) → w i = 1)
    (hTp_sub_T : Tplus ⊆ U.filter (fun i => μ < matVec (shiftedMat A lam_plus) w i / (m : ℝ)))
    (hTp_gt : ∀ i ∈ Tplus, (1 + ε') * μ < matVec (shiftedMat A lam_plus) w i / (m : ℝ))
    (ht_def : t = (Tplus.card : ℝ) / (m : ℝ)) :
    ∀ w' ∈ boxPolytope (U \ Tplus) α,
      F_sh A lam_plus w' ≤
        (1 / 2) * α ^ 2 * C_init * ρ' * Real.exp (-ε' * (D + t) / α) := by
  intro w' hw'
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  let d : Fin m → ℝ := fun i => matVec (shiftedMat A lam_plus) w i / (m : ℝ)
  have hdesc := concave_peeling_descent A hAsymm lam_plus hspec hm_pos U Tplus α μ w hw
    hkkt_pos hkkt_sat hTp_sub_T w' hw'
  have hsum_lb : ε' * μ * (Tplus.card : ℝ) ≤ ∑ i ∈ Tplus, (d i - μ) := by
    calc ε' * μ * (Tplus.card : ℝ) = ∑ _i ∈ Tplus, (ε' * μ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ Tplus, (d i - μ) :=
          Finset.sum_le_sum (fun i hi => by linarith [hTp_gt i hi])
  have h1 : ε' * μ * t ≤ (∑ i ∈ Tplus, (d i - μ)) / (m : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hsum_lb hm_r.le
    have hlhs : ε' * μ * (Tplus.card : ℝ) / (m : ℝ) = ε' * μ * t := by rw [ht_def]; ring
    linarith
  have h2 : (ε' * t / α) * F_sh A lam_plus w = ε' * ((1 / 2) * (2 * F_sh A lam_plus w / α)) * t := by
    field_simp [hα_pos.ne']
  have h3 : ε' * ((1 / 2) * (2 * F_sh A lam_plus w / α)) * t ≤ ε' * μ * t := by
    have hpos : 0 ≤ ε' * t := mul_nonneg hε'_pos.le ht_pos.le
    have := mul_le_mul_of_nonneg_right hcaseA hpos
    linarith
  have hstep : F_sh A lam_plus w' ≤ (1 - ε' * t / α) * F_sh A lam_plus w := by linarith
  have hexp_step : (1 - ε' * t / α) ≤ Real.exp (-ε' * t / α) := by
    have h := Real.add_one_le_exp (-ε' * t / α)
    have heq : -ε' * t / α + 1 = 1 - ε' * t / α := by ring
    linarith
  have hexp_mul : Real.exp (-ε' * t / α) * Real.exp (-ε' * D / α) =
      Real.exp (-ε' * (D + t) / α) := by
    rw [← Real.exp_add]; congr 1; ring
  calc F_sh A lam_plus w'
      ≤ (1 - ε' * t / α) * F_sh A lam_plus w := hstep
    _ ≤ Real.exp (-ε' * t / α) * F_sh A lam_plus w :=
        mul_le_mul_of_nonneg_right hexp_step hH_pos.le
    _ ≤ Real.exp (-ε' * t / α) *
        ((1 / 2) * α ^ 2 * C_init * ρ' * Real.exp (-ε' * D / α)) :=
        mul_le_mul_of_nonneg_left hH_ub (Real.exp_pos _).le
    _ = (1 / 2) * α ^ 2 * C_init * ρ' *
        (Real.exp (-ε' * t / α) * Real.exp (-ε' * D / α)) := by ring
    _ = (1 / 2) * α ^ 2 * C_init * ρ' * Real.exp (-ε' * (D + t) / α) := by rw [hexp_mul]

end PolytopeAndKKT

end M1SpecAKS
