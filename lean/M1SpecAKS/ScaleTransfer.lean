import M1SpecAKS.Peeling
import M1SpecAKS.BernoulliBridges

/-!
# Shifted CND Scale-Transfer (Lemma G3.0) & Decoupled-Budget Saturated Peeling

Formalizes the core breakthrough of Gate 3 (`GATE3_REMOVE_LOG_EPS.md` §§1.1, 2.1):
1. **`lemma_g3_0_scale_transfer` & `lemma_g3_0_scale_transfer_ratio` (Lemma G3.0):**
   5-line Shifted CND Scale-Transfer inequality with exact `-κ` cancellation
   (zero `1/α` amplification of `κ`):
   `2 F_sh(w) / (α^2 ρ') ≤ 1 - κ + (β (1 - α) / (α (1 - β))) ε̃₀`
   for all `0 < α < β < 1` and every `w ∈ boxPolytope univ α`.
2. **`decoupled_peeling_halting`:**
   Decoupled-Budget Shifted Saturated Peeling decoupling the peeled-mass halting budget
   `η_stop` from the fractional output mass `α` (`α ≪ η_stop`), with exact KKT saturation,
   concave linear descent, complete Case B elimination, and boosted `exp(-ε' η_stop / α)`
   Case A decay.
3. **`decoupled_peeling_shift_removal`:**
   Shift removal converting shifted regularity on `W_sh = A - λ_+ I_m` into genuine
   `(1 + (11/10) ε')`-regularity on `A` under `κ ≤ (1/10) ε' c_deg α`.
4. **`core_extract_decoupled`:**
   End-to-end finite-graph extraction pipeline on `SimpleGraph (Fin m)` chaining
   `lemma3_2_bernoulli_cap_general → lemma_g3_0_scale_transfer → decoupled_peeling_shift_removal
   → lemma3_3_bernoulli_rounding_general`.
-/

open Finset BigOperators

namespace M1SpecAKS

section LemmaG3_0

/-- **Lemma G3.0 (Shifted CND Scale-Transfer Inequality — Exact `-κ` Cancellation).**
For any symmetric matrix `A` on `Fin m` (`m ≥ 1`), `λ_+ ≥ 0` with `OneSidedSpectralBound A λ_+`,
mean density `ρ' = (∑_{i,j} A_{ij}) / m^2 > 0`, `κ = λ_+ / (m ρ')`, scales `0 < α < β < 1`,
and fractional cap `HasFractionalCap A β ((1 + ε̃₀) ρ')`, every `w ∈ boxPolytope univ α` obeys:
`F_sh A λ_+ w ≤ (1/2) α^2 (1 - κ + (β (1 - α) / (α (1 - β))) ε̃₀) ρ'`. -/
theorem lemma_g3_0_scale_transfer {m : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A)
    (lam_plus : ℝ) (hlam : 0 ≤ lam_plus) (hspec : OneSidedSpectralBound A lam_plus)
    (ρ' : ℝ) (hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, A i j) / ((m : ℝ) ^ 2))
    (hρ'_pos : 0 < ρ')
    {α β ε_tilde : ℝ} (hα_pos : 0 < α) (hα_lt_β : α < β) (hβ_lt1 : β < 1)
    (hcap : HasFractionalCap A β ((1 + ε_tilde) * ρ'))
    (w : Fin m → ℝ) (hw : w ∈ boxPolytope Finset.univ α) :
    let κ : ℝ := lam_plus / ((m : ℝ) * ρ')
    F_sh A lam_plus w ≤
      (1 / 2) * α ^ 2 * (1 - κ + (β * (1 - α) / (α * (1 - β))) * ε_tilde) * ρ' := by
  intro κ
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hβ_pos : 0 < β := lt_trans hα_pos hα_lt_β
  have h1α_pos : 0 < 1 - α := by linarith
  have h1β_pos : 0 < 1 - β := by linarith
  set W := shiftedMat A lam_plus
  have hWsymm : IsSymmMat W := shiftedMat_symm A lam_plus hAsymm
  set S_ww : ℝ := quadForm W w
  set S_1w : ℝ := ∑ i : Fin m, ∑ j : Fin m, W i j * w j
  set S_11 : ℝ := ∑ i : Fin m, ∑ j : Fin m, W i j
  have hS11_eq : S_11 = (1 - κ) * ρ' * (m : ℝ) ^ 2 := by
    dsimp [S_11, W, κ]
    rw [sum_shiftedMat_eq A lam_plus Finset.univ, Finset.card_univ, Fintype.card_fin]
    have hsumA : (∑ i : Fin m, ∑ j : Fin m, A i j) = ρ' * (m : ℝ) ^ 2 := by
      rw [hρ'_def]; field_simp
    rw [hsumA]
    field_simp
  -- Symmetry helper: ∑ i, ∑ j, w i * W i j = S_1w
  have hS1w_symm : (∑ i : Fin m, ∑ j : Fin m, w i * W i j) = S_1w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hWsymm j i]; ring
  have hmul2 : ∀ (k : ℝ) (f : Fin m → Fin m → ℝ),
      (∑ i : Fin m, ∑ j : Fin m, k * f i j) = k * ∑ i : Fin m, ∑ j : Fin m, f i j := by
    intro k f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
  -- Step 1: u = w - α 1_m ∈ 1_m^⊥ gives uᵀ W_sh u ≤ 0 ⟹ 2 α S_1w ≥ S_ww + α^2 S_11
  let u : Fin m → ℝ := fun i => w i - α
  have hu_orth : ∑ i : Fin m, u i = 0 := by
    dsimp [u]
    rw [Finset.sum_sub_distrib, hw.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    ring
  have hu_nonpos : quadForm W u ≤ 0 := quadForm_shiftedMat_nonpos_on_orth A lam_plus hspec u hu_orth
  have hu_exp : quadForm W u = S_ww - 2 * α * S_1w + α ^ 2 * S_11 := by
    unfold quadForm
    have hterm : ∀ i j : Fin m,
        u i * W i j * u j =
        w i * W i j * w j - α * (w i * W i j) - α * (W i j * w j) + α ^ 2 * W i j := by
      intro i j; dsimp [u]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hmul2 α (fun i j => w i * W i j), hS1w_symm,
        hmul2 α (fun i j => W i j * w j), hmul2 (α ^ 2) W]
    dsimp [S_ww, S_1w, S_11]; unfold quadForm; ring
  have hS1w_lb : S_ww + α ^ 2 * S_11 ≤ 2 * α * S_1w := by linarith
  -- Step 2: Convex combination w' = c 1_m + (1 - c) w ∈ F_m(β)
  set c : ℝ := (β - α) / (1 - α)
  have hc_pos : 0 < c := div_pos (by linarith) h1α_pos
  have h1c_eq : 1 - c = (1 - β) / (1 - α) := by dsimp [c]; field_simp; ring
  have h1c_pos : 0 < 1 - c := by rw [h1c_eq]; exact div_pos h1β_pos h1α_pos
  have hc_le1 : c ≤ 1 := by linarith
  have hcomb_β : c + (1 - c) * α = β := by rw [h1c_eq]; dsimp [c]; field_simp; ring
  let w' : Fin m → ℝ := fun i => c + (1 - c) * w i
  have hw'_box : ∀ i : Fin m, 0 ≤ w' i ∧ w' i ≤ 1 := by
    intro i
    have hwi := hw.1 i
    dsimp [w']
    exact ⟨by nlinarith, by nlinarith⟩
  have hw'_sum : ∑ i : Fin m, w' i = β * (m : ℝ) := by
    dsimp [w']
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hw.2.2]
    have : (m : ℝ) * c + (1 - c) * (α * (m : ℝ)) = (c + (1 - c) * α) * (m : ℝ) := by ring
    rw [this, hcomb_β]
  -- Exact expansion of (w')ᵀ W_sh w'
  have hw'_exp : quadForm W w' =
      c ^ 2 * S_11 + 2 * c * (1 - c) * S_1w + (1 - c) ^ 2 * S_ww := by
    unfold quadForm
    have hterm : ∀ i j : Fin m,
        w' i * W i j * w' j =
        c ^ 2 * W i j + c * (1 - c) * (W i j * w j) + c * (1 - c) * (w i * W i j) +
        (1 - c) ^ 2 * (w i * W i j * w j) := by
      intro i j; dsimp [w']; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [hmul2 (c ^ 2) W, hmul2 (c * (1 - c)) (fun i j => W i j * w j),
        hmul2 (c * (1 - c)) (fun i j => w i * W i j), hS1w_symm,
        hmul2 ((1 - c) ^ 2) (fun i j => w i * W i j * w j)]
    dsimp [S_ww, S_1w, S_11]; unfold quadForm; ring
  -- Lower bound on (w')ᵀ W_sh w' using 2 α S_1w ≥ S_ww + α^2 S_11
  have h2c_lb : (c * (1 - c) / α) * S_ww + c * (1 - c) * α * S_11 ≤ 2 * c * (1 - c) * S_1w := by
    have hfac : 0 < c * (1 - c) / α := div_pos (mul_pos hc_pos h1c_pos) hα_pos
    have hmul := mul_le_mul_of_nonneg_left hS1w_lb hfac.le
    have hlhs : c * (1 - c) / α * (S_ww + α ^ 2 * S_11) =
        (c * (1 - c) / α) * S_ww + c * (1 - c) * α * S_11 := by
      field_simp [hα_pos.ne']
    have hrhs : c * (1 - c) / α * (2 * α * S_1w) = 2 * c * (1 - c) * S_1w := by
      field_simp [hα_pos.ne']
    linarith
  have hw'_lb : (β * (β - α) / (1 - α)) * S_11 + (β * (1 - β) / (α * (1 - α))) * S_ww ≤
      quadForm W w' := by
    have hc1 : c ^ 2 + c * (1 - c) * α = β * (β - α) / (1 - α) := by
      have : c ^ 2 + c * (1 - c) * α = c * (c + (1 - c) * α) := by ring
      rw [this, hcomb_β]; dsimp [c]; ring
    have hc2 : (1 - c) ^ 2 + c * (1 - c) / α = β * (1 - β) / (α * (1 - α)) := by
      have : (1 - c) ^ 2 + c * (1 - c) / α = (1 - c) / α * (c + (1 - c) * α) := by
        field_simp [hα_pos.ne']; ring
      rw [this, hcomb_β, h1c_eq]; field_simp [hα_pos.ne', h1α_pos.ne']
    rw [← hc1, ← hc2]
    linarith
  have hw'_cs : β ^ 2 * (m : ℝ) ≤ ∑ i : Fin m, (w' i) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin m)) w'
    rw [Finset.card_univ, Fintype.card_fin, hw'_sum] at hcs
    have h1 : (m : ℝ) * (β ^ 2 * (m : ℝ)) ≤ (m : ℝ) * ∑ i : Fin m, (w' i) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left h1 hmpos
  have hw'_ub : quadForm W w' ≤ β ^ 2 * (1 - κ + ε_tilde) * ρ' * (m : ℝ) ^ 2 := by
    have hcap_w' := hcap w' hw'_box (by rw [hw'_sum])
    rw [hw'_sum] at hcap_w'
    dsimp [W]
    rw [quadForm_shiftedMat]
    have hlam_cs : lam_plus * (β ^ 2 * (m : ℝ)) ≤ lam_plus * ∑ i : Fin m, (w' i) ^ 2 :=
      mul_le_mul_of_nonneg_left hw'_cs hlam
    have hlam_eq : lam_plus * (β ^ 2 * (m : ℝ)) = β ^ 2 * κ * ρ' * (m : ℝ) ^ 2 := by
      dsimp [κ]; field_simp
    linarith
  -- Step 4: Exact -κ cancellation using β^2 - β(β-α)/(1-α) = α β (1-β) / (1-α)
  have hcomb : (β * (1 - β) / (α * (1 - α))) * S_ww ≤
      (α * β * (1 - β) / (1 - α)) * (1 - κ) * ρ' * (m : ℝ) ^ 2 +
      β ^ 2 * ε_tilde * ρ' * (m : ℝ) ^ 2 := by
    have hcancel : β ^ 2 - β * (β - α) / (1 - α) = α * β * (1 - β) / (1 - α) := by
      field_simp [h1α_pos.ne']; ring
    rw [hS11_eq] at hw'_lb
    have hdiff : (β * (1 - β) / (α * (1 - α))) * S_ww ≤
        (β ^ 2 - β * (β - α) / (1 - α)) * (1 - κ) * ρ' * (m : ℝ) ^ 2 +
        β ^ 2 * ε_tilde * ρ' * (m : ℝ) ^ 2 := by
      linarith
    rwa [hcancel] at hdiff
  -- Divide by 2 m^2 * (β (1 - β) / (α (1 - α))) > 0
  have hden_pos : 0 < 2 * (m : ℝ) ^ 2 * (β * (1 - β) / (α * (1 - α))) := by positivity
  have hmul_F : 2 * (m : ℝ) ^ 2 * (β * (1 - β) / (α * (1 - α))) * F_sh A lam_plus w =
      (β * (1 - β) / (α * (1 - α))) * S_ww := by
    unfold F_sh; dsimp [S_ww, W]; field_simp
  have hrhs_eq : (α * β * (1 - β) / (1 - α)) * (1 - κ) * ρ' * (m : ℝ) ^ 2 +
      β ^ 2 * ε_tilde * ρ' * (m : ℝ) ^ 2 =
      2 * (m : ℝ) ^ 2 * (β * (1 - β) / (α * (1 - α))) *
        ((1 / 2) * α ^ 2 * (1 - κ + (β * (1 - α) / (α * (1 - β))) * ε_tilde) * ρ') := by
    field_simp [hα_pos.ne', hβ_pos.ne', h1α_pos.ne', h1β_pos.ne']
  rw [← hmul_F, hrhs_eq] at hcomb
  exact le_of_mul_le_mul_left hcomb hden_pos

/-- Ratio form of Lemma G3.0:
`2 F_sh(w) / (α^2 ρ') ≤ 1 - κ + (β (1 - α) / (α (1 - β))) ε̃₀`. -/
theorem lemma_g3_0_scale_transfer_ratio {m : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A)
    (lam_plus : ℝ) (hlam : 0 ≤ lam_plus) (hspec : OneSidedSpectralBound A lam_plus)
    (ρ' : ℝ) (hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, A i j) / ((m : ℝ) ^ 2))
    (hρ'_pos : 0 < ρ')
    {α β ε_tilde : ℝ} (hα_pos : 0 < α) (hα_lt_β : α < β) (hβ_lt1 : β < 1)
    (hcap : HasFractionalCap A β ((1 + ε_tilde) * ρ'))
    (w : Fin m → ℝ) (hw : w ∈ boxPolytope Finset.univ α) :
    let κ : ℝ := lam_plus / ((m : ℝ) * ρ')
    (2 * F_sh A lam_plus w) / (α ^ 2 * ρ') ≤
      1 - κ + (β * (1 - α) / (α * (1 - β))) * ε_tilde := by
  have h := lemma_g3_0_scale_transfer hm A hAsymm lam_plus hlam hspec ρ' hρ'_def hρ'_pos
    hα_pos hα_lt_β hβ_lt1 hcap w hw
  rw [div_le_iff₀ (by positivity : 0 < α ^ 2 * ρ')]
  linarith

end LemmaG3_0

section DecoupledBudgetPeeling

/-- **Decoupled-Budget Shifted Saturated Peeling (Halting & Shifted Regularity).**
Decouples the peeled-mass halting budget `η_stop` from the fractional output mass `α`.
Under `η_stop + 2 α < 1`, initial energy bound `F_sh(w) ≤ (1/2) α^2 C_init ρ'` on `P(univ, α)`,
uniform shifted-density floor `d_sh(S) > c_lb ρ'` for all `S` with `1 - |S|/m ≤ η_stop + α`,
and boosted Case A halting condition `C_init exp(-ε' η_stop / α) ≤ c_lb`, saturated peeling
eliminates Case B identically and halts with peeled mass `D < η_stop`, returning `w ∈ [0,1]^m`
of mass `α m` and `μ_sh > (c_lb / (1 + ε')) α ρ' m` with `μ_sh ≤ (W_sh w)_i ≤ (1 + ε') μ_sh`
for all `i` with `w_i > 0`. -/
theorem decoupled_peeling_halting {m : ℕ} (hm : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A)
    (lam_plus ε' α η_stop C_init c_lb ρ' : ℝ)
    (hspec : OneSidedSpectralBound A lam_plus)
    (hε'_pos : 0 < ε')
    (hα_pos : 0 < α) (hη_pos : 0 < η_stop)
    (hbudget : η_stop + 2 * α < 1)
    (hρ'_pos : 0 < ρ')
    (hc_lb_pos : 0 < c_lb)
    (hinit : ∀ w ∈ boxPolytope Finset.univ α,
      F_sh A lam_plus w ≤ (1 / 2) * α ^ 2 * C_init * ρ')
    (hfloor : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ η_stop + α →
      c_lb * ρ' < shiftedDensity A lam_plus S)
    (hcontra : C_init * Real.exp (-ε' * η_stop / α) ≤ c_lb) :
    ∃ (w : Fin m → ℝ) (μ_sh : ℝ),
      (∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i : Fin m, w i = α * (m : ℝ)) ∧
      ((c_lb / (1 + ε')) * α * ρ' * (m : ℝ) < μ_sh) ∧
      (∀ i : Fin m, 0 < w i →
        μ_sh ≤ matVec (shiftedMat A lam_plus) w i ∧
        matVec (shiftedMat A lam_plus) w i ≤ (1 + ε') * μ_sh) := by
  classical
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  -- Helper: any subset S with 1 - |S|/m ≤ η_stop + α has 0 < |S|, α m < |S|, and d_sh(S) > c_lb ρ'
  have hsubset_info : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ η_stop + α →
      0 < S.card ∧ α * (m : ℝ) < (S.card : ℝ) ∧ c_lb * ρ' < shiftedDensity A lam_plus S := by
    intro S hη_le
    have hS_gt_α : α * (m : ℝ) < (S.card : ℝ) := by
      have hdiv : α < (S.card : ℝ) / (m : ℝ) := by linarith
      exact (lt_div_iff₀ hm_r).mp hdiv
    have hS_pos : 0 < S.card := by
      have : (0 : ℝ) < (S.card : ℝ) := lt_trans (mul_pos hα_pos hm_r) hS_gt_α
      exact_mod_cast this
    exact ⟨hS_pos, hS_gt_α, hfloor S hη_le⟩
  -- Deduce 0 < C_init from the uniform vector on univ
  have hC_init_pos : 0 < C_init := by
    have huniv_le : 1 - ((Finset.univ : Finset (Fin m)).card : ℝ) / (m : ℝ) ≤ η_stop + α := by
      rw [Finset.card_univ, Fintype.card_fin, div_self hm_r.ne', sub_self]; linarith
    rcases hsubset_info Finset.univ huniv_le with ⟨hpos, hgt, hd⟩
    have hv_mem := uniformVec_mem_boxPolytope Finset.univ α hα_pos.le hpos hgt.le
    have hub := hinit _ hv_mem
    rw [F_sh_uniform_eq A lam_plus α Finset.univ hm_pos hpos] at hub
    have hfac : 0 < (1 / 2) * α ^ 2 * ρ' := by positivity
    have h1 : (1 / 2) * α ^ 2 * (c_lb * ρ') < (1 / 2) * α ^ 2 * (C_init * ρ') := by
      have := mul_lt_mul_of_pos_left hd (by positivity : 0 < (1 / 2) * α ^ 2)
      linarith
    have h2 : c_lb < C_init := by nlinarith
    linarith
  -- Strong induction on k = |U|
  have hind : ∀ k : ℕ, ∀ U : Finset (Fin m), U.card = k →
      let D : ℝ := 1 - (U.card : ℝ) / (m : ℝ)
      D < η_stop →
      (∀ w ∈ boxPolytope U α,
        F_sh A lam_plus w ≤ (1 / 2) * α ^ 2 * C_init * ρ' * Real.exp (-ε' * D / α)) →
      ∃ (w : Fin m → ℝ) (μ_sh : ℝ),
        (∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) ∧
        (∑ i : Fin m, w i = α * (m : ℝ)) ∧
        ((c_lb / (1 + ε')) * α * ρ' * (m : ℝ) < μ_sh) ∧
        (∀ i : Fin m, 0 < w i →
          μ_sh ≤ matVec (shiftedMat A lam_plus) w i ∧
          matVec (shiftedMat A lam_plus) w i ≤ (1 + ε') * μ_sh) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U hcard D hD_lt hH_ub
      rcases hsubset_info U (by dsimp [D] at hD_lt; linarith) with ⟨hU_pos, hU_gt_α, hdU_lb⟩
      rcases exists_maximizer_F_sh A lam_plus U α hα_pos.le hU_pos hU_gt_α.le with ⟨w, hw, hmax⟩
      set H : ℝ := F_sh A lam_plus w
      have hvU_mem := uniformVec_mem_boxPolytope U α hα_pos.le hU_pos hU_gt_α.le
      have hH_lb_dsh : (1 / 2) * α ^ 2 * shiftedDensity A lam_plus U ≤ H := by
        rw [← F_sh_uniform_eq A lam_plus α U hm_pos hU_pos]
        exact hmax hvU_mem
      have hH_pos : 0 < H := by
        have : 0 < (1 / 2) * α ^ 2 * (c_lb * ρ') := by positivity
        nlinarith
      rcases kkt_optimality A hAsymm lam_plus hm_pos U α hα_pos hU_gt_α w hw hmax with
        ⟨μ, hkkt_pos, _, hkkt_sat, hT_card, hT_excess⟩
      let d : Fin m → ℝ := fun i => matVec (shiftedMat A lam_plus) w i / (m : ℝ)
      let T : Finset (Fin m) := U.filter (fun i => μ < d i)
      set dbar : ℝ := 2 * H / α
      have hdbar_pos : 0 < dbar := div_pos (by linarith) hα_pos
      -- Case B elimination: μ < (1/2) dbar forces H(U \ T) < 0, contradicting hfloor on U \ T
      have hcaseA : (1 / 2) * dbar ≤ μ := by
        by_contra hB
        push Not at hB
        have hT_sum_gt : H < (∑ i ∈ T, (d i - μ)) / (m : ℝ) := by
          have h1 : α * μ < α * ((1 / 2) * dbar) := mul_lt_mul_of_pos_left hB hα_pos
          have h2 : α * ((1 / 2) * dbar) = H := by dsimp [dbar]; field_simp
          linarith [hT_excess]
        have hT_sub_U : T ⊆ U := Finset.filter_subset _ U
        let U' : Finset (Fin m) := U \ T
        have hD'_le : 1 - (U'.card : ℝ) / (m : ℝ) ≤ η_stop + α := by
          have hcard' : (U'.card : ℝ) = (U.card : ℝ) - (T.card : ℝ) := by
            rw [Finset.card_sdiff_of_subset hT_sub_U, Nat.cast_sub (Finset.card_le_card hT_sub_U)]
          have hT_div : (T.card : ℝ) / (m : ℝ) ≤ α := (div_le_iff₀ hm_r).mpr hT_card
          rw [hcard', sub_div]; dsimp [D] at hD_lt; linarith
        rcases hsubset_info U' hD'_le with ⟨hU'_pos, hU'_gt_α, hdU'_lb⟩
        rcases exists_maximizer_F_sh A lam_plus U' α hα_pos.le hU'_pos hU'_gt_α.le with
          ⟨w', hw', hmax'⟩
        have hdesc := concave_peeling_descent A hAsymm lam_plus hspec hm_pos U T α μ w hw
          hkkt_pos hkkt_sat (Finset.Subset.refl T) w' hw'
        have hH'_neg : F_sh A lam_plus w' < 0 := by linarith
        have hvU'_mem := uniformVec_mem_boxPolytope U' α hα_pos.le hU'_pos hU'_gt_α.le
        have h1 : F_sh A lam_plus (fun i => if i ∈ U' then α * (m : ℝ) / (U'.card : ℝ) else 0) ≤
            F_sh A lam_plus w' := hmax' hvU'_mem
        rw [F_sh_uniform_eq A lam_plus α U' hm_pos hU'_pos] at h1
        have h2 : 0 < (1 / 2) * α ^ 2 * (c_lb * ρ') := by positivity
        nlinarith
      have hμ_pos : 0 < μ := by linarith
      let Tplus : Finset (Fin m) := U.filter (fun i => (1 + ε') * μ < d i)
      by_cases hhalt : Tplus = ∅
      · -- Subcase A1: Tplus = ∅ → HALT!
        have hall_ub : ∀ i ∈ U, 0 < w i → d i ≤ (1 + ε') * μ := by
          intro i hiU _
          by_contra hgt; push Not at hgt
          have : i ∈ Tplus := Finset.mem_filter.mpr ⟨hiU, hgt⟩
          rw [hhalt] at this; exact Finset.notMem_empty i this
        refine ⟨w, (m : ℝ) * μ, hw.1, hw.2.2, ?_, ?_⟩
        · exact peeling_caseA_halted_floor_general hm_pos A lam_plus ε' α ρ' c_lb μ
            hε'_pos hα_pos hρ'_pos U w hw hdU_lb hH_lb_dsh hall_ub
        · intro i hwi
          have hiU : i ∈ U := by
            by_contra hnot; linarith [hw.2.1 i hnot]
          have hge : μ ≤ d i := hkkt_pos i hiU hwi
          have hle : d i ≤ (1 + ε') * μ := hall_ub i hiU hwi
          have hdi_eq : matVec (shiftedMat A lam_plus) w i = (m : ℝ) * d i := by
            dsimp [d]; field_simp
          rw [hdi_eq]
          refine ⟨mul_le_mul_of_nonneg_left hge hm_r.le, ?_⟩
          have : (1 + ε') * ((m : ℝ) * μ) = (m : ℝ) * ((1 + ε') * μ) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hle hm_r.le
      · -- Subcase A2: Tplus ≠ ∅ → peel Tplus and apply boosted Case A decay
        have hTp_ne : Tplus.Nonempty := Finset.nonempty_iff_ne_empty.mpr hhalt
        have hTp_sub_T : Tplus ⊆ T := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiU, hgt⟩
          refine Finset.mem_filter.mpr ⟨hiU, ?_⟩
          have hmul_pos : 0 < ε' * μ := mul_pos hε'_pos hμ_pos
          linarith
        have hTp_sub_U : Tplus ⊆ U := Finset.Subset.trans hTp_sub_T (Finset.filter_subset _ U)
        let U' : Finset (Fin m) := U \ Tplus
        set t : ℝ := (Tplus.card : ℝ) / (m : ℝ)
        have ht_pos : 0 < t := div_pos (by exact_mod_cast hTp_ne.card_pos) hm_r
        have ht_le_α : t ≤ α := by
          have hle : (Tplus.card : ℝ) ≤ (T.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hTp_sub_T
          exact (div_le_iff₀ hm_r).mpr (le_trans hle hT_card)
        set D' : ℝ := 1 - (U'.card : ℝ) / (m : ℝ)
        have hD'_eq : D' = D + t := by
          have hcard' : (U'.card : ℝ) = (U.card : ℝ) - (Tplus.card : ℝ) := by
            rw [Finset.card_sdiff_of_subset hTp_sub_U, Nat.cast_sub (Finset.card_le_card hTp_sub_U)]
          dsimp [D', D, t]; rw [hcard', sub_div]; ring
        have hD'_lt_bud : D' < η_stop + α := by linarith
        have hH'_ub : ∀ w' ∈ boxPolytope U' α,
            F_sh A lam_plus w' ≤
              (1 / 2) * α ^ 2 * C_init * ρ' * Real.exp (-ε' * D' / α) := by
          rw [hD'_eq]
          exact peeling_caseA_step_decay_general hm_pos A hAsymm lam_plus hspec hε'_pos hα_pos ht_pos
            U Tplus w hw hH_pos (hH_ub w hw) hcaseA hkkt_pos hkkt_sat hTp_sub_T
            (fun i hi => (Finset.mem_filter.mp hi).2) rfl
        by_cases hD'_lt : D' < η_stop
        · have hcard_lt : U'.card < k := by
            have h : U'.card = U.card - Tplus.card := Finset.card_sdiff_of_subset hTp_sub_U
            have hTp_pos : 0 < Tplus.card := hTp_ne.card_pos
            have hle : Tplus.card ≤ U.card := Finset.card_le_card hTp_sub_U
            omega
          exact ih U'.card hcard_lt U' rfl hD'_lt hH'_ub
        · -- D' ∈ [η_stop, η_stop + α): boosted Case A decay contradicts hfloor!
          exfalso
          push Not at hD'_lt
          rcases hsubset_info U' hD'_lt_bud.le with ⟨hU'_pos, hU'_gt_α, hdU'_lb⟩
          have hvU'_mem := uniformVec_mem_boxPolytope U' α hα_pos.le hU'_pos hU'_gt_α.le
          have hUb_v := hH'_ub _ hvU'_mem
          rw [F_sh_uniform_eq A lam_plus α U' hm_pos hU'_pos] at hUb_v
          have hexp_le : Real.exp (-ε' * D' / α) ≤ Real.exp (-ε' * η_stop / α) := by
            apply Real.exp_le_exp.mpr
            have h1 : -ε' * D' ≤ -ε' * η_stop := by nlinarith
            exact div_le_div_of_nonneg_right h1 hα_pos.le
          have hfac_pos : 0 < (1 / 2) * α ^ 2 := by positivity
          have h1 : (1 / 2) * α ^ 2 * shiftedDensity A lam_plus U' ≤
              (1 / 2) * α ^ 2 * (C_init * Real.exp (-ε' * η_stop / α) * ρ') := by
            have h2 := mul_le_mul_of_nonneg_left hexp_le
              (by positivity : 0 ≤ (1 / 2) * α ^ 2 * C_init * ρ')
            linarith
          have hd_ub : shiftedDensity A lam_plus U' ≤
              C_init * Real.exp (-ε' * η_stop / α) * ρ' :=
            le_of_mul_le_mul_left h1 hfac_pos
          have hcontra_ρ : C_init * Real.exp (-ε' * η_stop / α) * ρ' ≤ c_lb * ρ' :=
            mul_le_mul_of_nonneg_right hcontra hρ'_pos.le
          linarith
  -- Apply strong induction at U_0 = Finset.univ (D_0 = 0 < η_stop)
  refine hind m Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]) ?_ ?_
  · rw [Finset.card_univ, Fintype.card_fin, div_self hm_r.ne', sub_self]
    exact hη_pos
  · intro w hw
    have hD0 : (1 : ℝ) - ((Finset.univ : Finset (Fin m)).card : ℝ) / (m : ℝ) = 0 := by
      rw [Finset.card_univ, Fintype.card_fin, div_self hm_r.ne', sub_self]
    rw [hD0]
    simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
    exact hinit w hw

/-- **Decoupled-Budget Shift Removal (True Graph Regularity on `A`).**
Adding back `+ λ_+ w_i` to the output of `decoupled_peeling_halting` yields
`d_min ≤ (A w)_i ≤ (1 + (11/10) ε') d_min` on `{w_i > 0}` with `c_deg α ρ' m < d_min ≤ α m`
under `κ = λ_+ / (m ρ') ≤ (1/10) ε' c_deg α`. -/
theorem decoupled_peeling_shift_removal {m : ℕ} (hm : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (hAle1 : ∀ i j, A i j ≤ 1)
    (lam_plus ε' α η_stop C_init c_lb c_deg ρ' : ℝ)
    (hlam : 0 ≤ lam_plus) (hspec : OneSidedSpectralBound A lam_plus)
    (hε'_pos : 0 < ε')
    (hα_pos : 0 < α) (hη_pos : 0 < η_stop)
    (hbudget : η_stop + 2 * α < 1)
    (hρ'_pos : 0 < ρ')
    (hc_lb_pos : 0 < c_lb)
    (_hc_deg_pos : 0 < c_deg) (hc_deg_le : c_deg ≤ c_lb / (1 + ε'))
    (hinit : ∀ w ∈ boxPolytope Finset.univ α,
      F_sh A lam_plus w ≤ (1 / 2) * α ^ 2 * C_init * ρ')
    (hfloor : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ η_stop + α →
      c_lb * ρ' < shiftedDensity A lam_plus S)
    (hcontra : C_init * Real.exp (-ε' * η_stop / α) ≤ c_lb)
    (hκ_shift : lam_plus / ((m : ℝ) * ρ') ≤ (1 / 10) * ε' * c_deg * α) :
    ∃ (w : Fin m → ℝ) (d_min : ℝ),
      (∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i : Fin m, w i = α * (m : ℝ)) ∧
      (c_deg * α * ρ' * (m : ℝ) < d_min) ∧
      (d_min ≤ α * (m : ℝ)) ∧
      (∀ i : Fin m, 0 < w i →
        d_min ≤ matVec A w i ∧ matVec A w i ≤ (1 + (11 / 10 : ℝ) * ε') * d_min) := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  rcases decoupled_peeling_halting hm A hAsymm lam_plus ε' α η_stop C_init c_lb ρ'
      hspec hε'_pos hα_pos hη_pos hbudget hρ'_pos hc_lb_pos hinit hfloor hcontra with
    ⟨w, d_min, hw_box, hw_sum, hd_lb, hreg_sh⟩
  have hd_cdeg : c_deg * α * ρ' * (m : ℝ) < d_min := by
    have hfac : 0 < α * ρ' * (m : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hc_deg_le hfac.le
    linarith
  have hd_le_αm : d_min ≤ α * (m : ℝ) := by
    have hex : ∃ i : Fin m, 0 < w i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin m, w i = 0 :=
        Finset.sum_eq_zero (fun i _ => le_antisymm (hall i) (hw_box i).1)
      linarith [mul_pos hα_pos hm_r, hw_sum]
    rcases hex with ⟨i, hwi⟩
    have hge := (hreg_sh i hwi).1
    rw [matVec_shiftedMat] at hge
    have hAw_le : matVec A w i ≤ α * (m : ℝ) := by
      unfold matVec
      calc ∑ j : Fin m, A i j * w j
          ≤ ∑ j : Fin m, 1 * w j :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hAle1 i j) (hw_box j).1)
        _ = α * (m : ℝ) := by simp [hw_sum]
    have hlamw : 0 ≤ lam_plus * w i := mul_nonneg hlam (hw_box i).1
    linarith
  have hlam_ratio : lam_plus ≤ ((1 / 10 : ℝ) * ε') * d_min := by
    have hlam_ub : lam_plus ≤ (1 / 10) * ε' * c_deg * α * ((m : ℝ) * ρ') :=
      (div_le_iff₀ (mul_pos hm_r hρ'_pos)).mp hκ_shift
    have hmul : (1 / 10 : ℝ) * ε' * (c_deg * α * ρ' * (m : ℝ)) =
        (1 / 10) * ε' * c_deg * α * ((m : ℝ) * ρ') := by ring
    nlinarith
  refine ⟨w, d_min, hw_box, hw_sum, hd_cdeg, hd_le_αm, ?_⟩
  intro i hwi
  rcases hreg_sh i hwi with ⟨hlo, hhi⟩
  rw [matVec_shiftedMat] at hlo hhi
  have hlamw_nonneg : 0 ≤ lam_plus * w i := mul_nonneg hlam (hw_box i).1
  have hlamw_le : lam_plus * w i ≤ lam_plus := by
    calc lam_plus * w i ≤ lam_plus * 1 := mul_le_mul_of_nonneg_left (hw_box i).2 hlam
      _ = lam_plus := mul_one _
  exact ⟨by linarith, by linarith⟩

/-- **Unified Finite-Graph Extraction Pipeline (Decoupled-Budget Scale-Transfer Engine).**
Given `G'` on `m` vertices (`2 ≤ m ≤ n`) with `CenteredSpectralCap (adjMat G') Λ`,
positive density `p' = d(G') > 0`, discrete cap at `(γ_0, ε_0)`, Hoeffding tail lift
to fractional scale `β_cap > γ_0` with excess `ε_tilde = ε_0 + δ_tail`, decoupled peeling
parameters `(α, η_stop, c_lb, c_deg)`, uniform shifted-density floor `c_lb`, boosted decay
contradiction, spectral threshold `Λ ≤ (1/20) ε c_deg α ((m - 1) p')`, and rounding floor
`ln(2 n + 1) ≤ (ε^2 / 192) c_deg α ((m - 1) p')`:
extracts a `(1 + ε)`-nearly regular induced subgraph `G'[R]` with `δ(G'[R]) ≥ 1` and
`|R| > (1 - ε / 8) α m`. -/
theorem core_extract_decoupled {m n : ℕ} (hm_ge2 : 2 ≤ m) (hmn : m ≤ n)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {ε Λ γ_0 β_cap ε_0 δ_tail α η_stop c_lb c_deg : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G') Λ)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hγ0_pos : 0 < γ_0) (hγ_lt_β : γ_0 < β_cap) (hβ_lt1 : β_cap < 1)
    (hε0_nonneg : 0 ≤ ε_0)
    (hdisc : ∀ S : Finset (Fin m),
      γ_0 * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + ε_0) * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)))
    (htail : (γ_0 / β_cap) ^ 2 * ((m : ℝ) ^ 2 / 2) *
        Real.exp (-2 * (β_cap - γ_0) ^ 2 * (m : ℝ)) ≤ δ_tail)
    (hα_pos : 0 < α) (hα_lt_β : α < β_cap)
    (hη_pos : 0 < η_stop) (hbudget : η_stop + 2 * α < 1)
    (hc_lb_pos : 0 < c_lb) (hc_deg_pos : 0 < c_deg) (hc_deg_le : c_deg ≤ c_lb / (1 + ε / 2))
    (hfloor : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ η_stop + α →
      HasFractionalCap (adjMat G') β_cap ((1 + ε_0 + δ_tail) * quadDensity G' Finset.univ) →
      c_lb * quadDensity G' Finset.univ < shiftedDensity (adjMat G') Λ S)
    (hcontra : (1 + (β_cap * (1 - α) / (α * (1 - β_cap))) * (ε_0 + δ_tail)) *
        Real.exp (-(ε / 2) * η_stop / α) ≤ c_lb)
    (hΛ : Λ ≤ (1 / 20) * ε * c_deg * α * (((m : ℝ) - 1) * combDensity G' Finset.univ))
    (hround : Real.log (2 * (n : ℝ) + 1) ≤
      (ε ^ 2 / 192) * c_deg * α * (((m : ℝ) - 1) * combDensity G' Finset.univ)) :
    ∃ R : Finset (Fin m),
      IsNearlyRegular G' R (1 + ε) ∧
      HasPosMinDeg G' R ∧
      (1 - ε / 8) * α * (m : ℝ) < (R.card : ℝ) := by
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    linarith
  set p' : ℝ := combDensity G' Finset.univ
  set ρ' : ℝ := quadDensity G' Finset.univ
  have hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, adjMat G' i j) / ((m : ℝ) ^ 2) := by
    dsimp [ρ', quadDensity]
    rw [Fintype.card_fin, doubleEdgeCount_cast_eq_sum_adjMat]
  have hmρ'_eq : (m : ℝ) * ρ' = ((m : ℝ) - 1) * p' := by
    dsimp [ρ', p']
    have h := quadDensity_eq_combDensity G' Finset.univ (by simpa using hm_ge2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [h]; field_simp
  have hρ'_pos : 0 < ρ' := by
    have : 0 < (m : ℝ) * ρ' := by rw [hmρ'_eq]; exact mul_pos hm1_pos hp'_pos
    nlinarith
  -- Step 1: Discrete-to-fractional cap lift via general Hoeffding bridge
  have hcap_raw := lemma3_2_bernoulli_cap_general hm_ge2 G' hγ0_pos hγ_lt_β hε0_nonneg
    hp'_pos hdisc htail
  have hcap : HasFractionalCap (adjMat G') β_cap ((1 + (ε_0 + δ_tail)) * ρ') := by
    have heq : 1 + (ε_0 + δ_tail) = 1 + ε_0 + δ_tail := by ring
    rw [heq]; exact hcap_raw
  -- Step 2: Initial energy bound via Lemma G3.0 (dropping -κ ≤ 0)
  set C_init : ℝ := 1 + (β_cap * (1 - α) / (α * (1 - β_cap))) * (ε_0 + δ_tail)
  have hinit : ∀ w ∈ boxPolytope Finset.univ α,
      F_sh (adjMat G') Λ w ≤ (1 / 2) * α ^ 2 * C_init * ρ' := by
    intro w hw
    have hst := lemma_g3_0_scale_transfer hm_pos (adjMat G') (adjMat_symm G') Λ hspec.1 hspec.2
      ρ' hρ'_def hρ'_pos hα_pos hα_lt_β hβ_lt1 hcap w hw
    have hκ_nonneg : 0 ≤ Λ / ((m : ℝ) * ρ') := div_nonneg hspec.1 (mul_pos hm_r hρ'_pos).le
    have hfac_nonneg : 0 ≤ (1 / 2) * α ^ 2 * ρ' := by positivity
    have h1 : 1 - Λ / ((m : ℝ) * ρ') +
        (β_cap * (1 - α) / (α * (1 - β_cap))) * (ε_0 + δ_tail) ≤ C_init := by
      dsimp [C_init]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hfac_nonneg
    linarith
  -- Step 3: Decoupled-Budget Shifted Saturated Peeling + Shift Removal
  set ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  have hκ_shift : Λ / ((m : ℝ) * ρ') ≤ (1 / 10) * ε' * c_deg * α := by
    rw [hmρ'_eq, div_le_iff₀ (mul_pos hm1_pos hp'_pos)]
    dsimp [ε']; linarith
  rcases decoupled_peeling_shift_removal hm_ge2 (adjMat G') (adjMat_symm G') (adjMat_le_one G')
      Λ ε' α η_stop C_init c_lb c_deg ρ' hspec.1 hspec.2 hε'_pos hα_pos hη_pos hbudget hρ'_pos
      hc_lb_pos hc_deg_pos hc_deg_le hinit (fun S hS => hfloor S hS hcap_raw) hcontra hκ_shift with
    ⟨w, d_min, hw_box, hw_sum, hd_cdeg, hd_le_αm, hreg_w⟩
  have hd_pos : 0 < d_min := lt_trans (by positivity) hd_cdeg
  have hd_le_W : d_min ≤ ∑ i : Fin m, w i := by rw [hw_sum]; exact hd_le_αm
  have hreg_w' : ∀ v : Fin m, 0 < w v →
      d_min ≤ matVec (adjMat G') w v ∧ matVec (adjMat G') w v ≤ (1 + 11 / 20 * ε) * d_min := by
    intro v hv
    have h := hreg_w v hv
    have h11 : 1 + (11 / 10 : ℝ) * ε' = 1 + 11 / 20 * ε := by dsimp [ε']; ring
    rwa [h11] at h
  -- Step 4: Verify strict rounding concentration floor and apply general Bernoulli rounding
  have hconc : Real.log (2 * (n : ℝ) + 1) < ε ^ 2 / 192 * d_min := by
    have hd_lb : c_deg * α * (((m : ℝ) - 1) * p') < d_min := by
      have : c_deg * α * ρ' * (m : ℝ) = c_deg * α * (((m : ℝ) - 1) * p') := by
        rw [← hmρ'_eq]; ring
      linarith
    have hmul := mul_lt_mul_of_pos_left hd_lb (by positivity : 0 < ε ^ 2 / 192)
    have hlhs : ε ^ 2 / 192 * (c_deg * α * (((m : ℝ) - 1) * p')) =
        (ε ^ 2 / 192) * c_deg * α * (((m : ℝ) - 1) * p') := by ring
    linarith
  rcases lemma3_3_bernoulli_rounding_general hmn G' hε0 hε1 w hw_box d_min hd_pos hd_le_W
      hreg_w' hconc with ⟨R, hR_reg, hR_pos, hR_card⟩
  refine ⟨R, hR_reg, hR_pos, ?_⟩
  rw [hw_sum] at hR_card
  linarith

/-- **Proposition 1.2 (Full Three-Zone Decoupled-Budget Shifted Saturated Peeling).**
Separates the intermediate positivity floor `c_mid` (on `[0, η_stop + α]`), the active-zone
halting floor `c_act` (on `[0, η_stop)`), and the halting-zone contradiction floor `c_halt`
(on `[η_stop, η_stop + α)`), serving as a unified black box for both `G3-5` and the `F3` baseline. -/
theorem decoupled_peeling_halting_two_floor {m : ℕ} (hm : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A)
    (lam_plus ε' α η_stop C_init c_mid c_act c_halt ρ' : ℝ)
    (hspec : OneSidedSpectralBound A lam_plus)
    (hε'_pos : 0 < ε')
    (hα_pos : 0 < α) (hη_pos : 0 < η_stop)
    (hbudget : η_stop + 2 * α < 1)
    (hρ'_pos : 0 < ρ')
    (hc_mid_pos : 0 < c_mid)
    (hinit : ∀ w ∈ boxPolytope Finset.univ α,
      F_sh A lam_plus w ≤ (1 / 2) * α ^ 2 * C_init * ρ')
    (hfloor_mid : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ η_stop + α →
      c_mid * ρ' < shiftedDensity A lam_plus S)
    (hfloor_act : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) < η_stop →
      c_act * ρ' < shiftedDensity A lam_plus S)
    (hfloor_halt : ∀ S : Finset (Fin m),
      η_stop ≤ 1 - (S.card : ℝ) / (m : ℝ) →
      1 - (S.card : ℝ) / (m : ℝ) < η_stop + α →
      c_halt * ρ' < shiftedDensity A lam_plus S)
    (hcontra : C_init * Real.exp (-ε' * η_stop / α) ≤ c_halt) :
    ∃ (w : Fin m → ℝ) (μ_sh : ℝ),
      (∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i : Fin m, w i = α * (m : ℝ)) ∧
      ((c_act / (1 + ε')) * α * ρ' * (m : ℝ) < μ_sh) ∧
      (∀ i : Fin m, 0 < w i →
        μ_sh ≤ matVec (shiftedMat A lam_plus) w i ∧
        matVec (shiftedMat A lam_plus) w i ≤ (1 + ε') * μ_sh) := by
  classical
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hsubset_info : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ η_stop + α →
      0 < S.card ∧ α * (m : ℝ) < (S.card : ℝ) ∧ c_mid * ρ' < shiftedDensity A lam_plus S := by
    intro S hη_le
    have hS_gt_α : α * (m : ℝ) < (S.card : ℝ) := by
      have hdiv : α < (S.card : ℝ) / (m : ℝ) := by linarith
      exact (lt_div_iff₀ hm_r).mp hdiv
    have hS_pos : 0 < S.card := by
      have : (0 : ℝ) < (S.card : ℝ) := lt_trans (mul_pos hα_pos hm_r) hS_gt_α
      exact_mod_cast this
    exact ⟨hS_pos, hS_gt_α, hfloor_mid S hη_le⟩
  have hC_init_pos : 0 < C_init := by
    have huniv_le : 1 - ((Finset.univ : Finset (Fin m)).card : ℝ) / (m : ℝ) ≤ η_stop + α := by
      rw [Finset.card_univ, Fintype.card_fin, div_self hm_r.ne', sub_self]; linarith
    rcases hsubset_info Finset.univ huniv_le with ⟨hpos, hgt, hd⟩
    have hv_mem := uniformVec_mem_boxPolytope Finset.univ α hα_pos.le hpos hgt.le
    have hub := hinit _ hv_mem
    rw [F_sh_uniform_eq A lam_plus α Finset.univ hm_pos hpos] at hub
    have hfac : 0 < (1 / 2) * α ^ 2 * ρ' := by positivity
    have h1 : (1 / 2) * α ^ 2 * (c_mid * ρ') < (1 / 2) * α ^ 2 * (C_init * ρ') := by
      have := mul_lt_mul_of_pos_left hd (by positivity : 0 < (1 / 2) * α ^ 2)
      linarith
    have h2 : c_mid < C_init := by nlinarith
    linarith
  have hind : ∀ k : ℕ, ∀ U : Finset (Fin m), U.card = k →
      let D : ℝ := 1 - (U.card : ℝ) / (m : ℝ)
      D < η_stop →
      (∀ w ∈ boxPolytope U α,
        F_sh A lam_plus w ≤ (1 / 2) * α ^ 2 * C_init * ρ' * Real.exp (-ε' * D / α)) →
      ∃ (w : Fin m → ℝ) (μ_sh : ℝ),
        (∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) ∧
        (∑ i : Fin m, w i = α * (m : ℝ)) ∧
        ((c_act / (1 + ε')) * α * ρ' * (m : ℝ) < μ_sh) ∧
        (∀ i : Fin m, 0 < w i →
          μ_sh ≤ matVec (shiftedMat A lam_plus) w i ∧
          matVec (shiftedMat A lam_plus) w i ≤ (1 + ε') * μ_sh) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U hcard D hD_lt hH_ub
      rcases hsubset_info U (by dsimp [D] at hD_lt; linarith) with ⟨hU_pos, hU_gt_α, _⟩
      have hdU_act : c_act * ρ' < shiftedDensity A lam_plus U := hfloor_act U hD_lt
      rcases exists_maximizer_F_sh A lam_plus U α hα_pos.le hU_pos hU_gt_α.le with ⟨w, hw, hmax⟩
      set H : ℝ := F_sh A lam_plus w
      have hvU_mem := uniformVec_mem_boxPolytope U α hα_pos.le hU_pos hU_gt_α.le
      have hH_lb_dsh : (1 / 2) * α ^ 2 * shiftedDensity A lam_plus U ≤ H := by
        rw [← F_sh_uniform_eq A lam_plus α U hm_pos hU_pos]
        exact hmax hvU_mem
      have hH_pos : 0 < H := by
        have hdU_mid : c_mid * ρ' < shiftedDensity A lam_plus U :=
          hfloor_mid U (by dsimp [D] at hD_lt; linarith)
        have : 0 < (1 / 2) * α ^ 2 * (c_mid * ρ') := by positivity
        nlinarith
      rcases kkt_optimality A hAsymm lam_plus hm_pos U α hα_pos hU_gt_α w hw hmax with
        ⟨μ, hkkt_pos, _, hkkt_sat, hT_card, hT_excess⟩
      let d : Fin m → ℝ := fun i => matVec (shiftedMat A lam_plus) w i / (m : ℝ)
      let T : Finset (Fin m) := U.filter (fun i => μ < d i)
      set dbar : ℝ := 2 * H / α
      have hdbar_pos : 0 < dbar := div_pos (by linarith) hα_pos
      have hcaseA : (1 / 2) * dbar ≤ μ := by
        by_contra hB
        push Not at hB
        have hT_sum_gt : H < (∑ i ∈ T, (d i - μ)) / (m : ℝ) := by
          have h1 : α * μ < α * ((1 / 2) * dbar) := mul_lt_mul_of_pos_left hB hα_pos
          have h2 : α * ((1 / 2) * dbar) = H := by dsimp [dbar]; field_simp
          linarith [hT_excess]
        have hT_sub_U : T ⊆ U := Finset.filter_subset _ U
        let U' : Finset (Fin m) := U \ T
        have hD'_le : 1 - (U'.card : ℝ) / (m : ℝ) ≤ η_stop + α := by
          have hcard' : (U'.card : ℝ) = (U.card : ℝ) - (T.card : ℝ) := by
            rw [Finset.card_sdiff_of_subset hT_sub_U, Nat.cast_sub (Finset.card_le_card hT_sub_U)]
          have hT_div : (T.card : ℝ) / (m : ℝ) ≤ α := (div_le_iff₀ hm_r).mpr hT_card
          rw [hcard', sub_div]; dsimp [D] at hD_lt; linarith
        rcases hsubset_info U' hD'_le with ⟨hU'_pos, hU'_gt_α, hdU'_lb⟩
        rcases exists_maximizer_F_sh A lam_plus U' α hα_pos.le hU'_pos hU'_gt_α.le with
          ⟨w', hw', hmax'⟩
        have hdesc := concave_peeling_descent A hAsymm lam_plus hspec hm_pos U T α μ w hw
          hkkt_pos hkkt_sat (Finset.Subset.refl T) w' hw'
        have hH'_neg : F_sh A lam_plus w' < 0 := by linarith
        have hvU'_mem := uniformVec_mem_boxPolytope U' α hα_pos.le hU'_pos hU'_gt_α.le
        have h1 : F_sh A lam_plus (fun i => if i ∈ U' then α * (m : ℝ) / (U'.card : ℝ) else 0) ≤
            F_sh A lam_plus w' := hmax' hvU'_mem
        rw [F_sh_uniform_eq A lam_plus α U' hm_pos hU'_pos] at h1
        have h2 : 0 < (1 / 2) * α ^ 2 * (c_mid * ρ') := by positivity
        nlinarith
      have hμ_pos : 0 < μ := by linarith
      let Tplus : Finset (Fin m) := U.filter (fun i => (1 + ε') * μ < d i)
      by_cases hhalt : Tplus = ∅
      · have hall_ub : ∀ i ∈ U, 0 < w i → d i ≤ (1 + ε') * μ := by
          intro i hiU _
          by_contra hgt; push Not at hgt
          have : i ∈ Tplus := Finset.mem_filter.mpr ⟨hiU, hgt⟩
          rw [hhalt] at this; exact Finset.notMem_empty i this
        refine ⟨w, (m : ℝ) * μ, hw.1, hw.2.2, ?_, ?_⟩
        · exact peeling_caseA_halted_floor_general hm_pos A lam_plus ε' α ρ' c_act μ
            hε'_pos hα_pos hρ'_pos U w hw hdU_act hH_lb_dsh hall_ub
        · intro i hwi
          have hiU : i ∈ U := by
            by_contra hnot; linarith [hw.2.1 i hnot]
          have hge : μ ≤ d i := hkkt_pos i hiU hwi
          have hle : d i ≤ (1 + ε') * μ := hall_ub i hiU hwi
          have hdi_eq : matVec (shiftedMat A lam_plus) w i = (m : ℝ) * d i := by
            dsimp [d]; field_simp
          rw [hdi_eq]
          refine ⟨mul_le_mul_of_nonneg_left hge hm_r.le, ?_⟩
          have : (1 + ε') * ((m : ℝ) * μ) = (m : ℝ) * ((1 + ε') * μ) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hle hm_r.le
      · have hTp_ne : Tplus.Nonempty := Finset.nonempty_iff_ne_empty.mpr hhalt
        have hTp_sub_T : Tplus ⊆ T := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiU, hgt⟩
          refine Finset.mem_filter.mpr ⟨hiU, ?_⟩
          have hmul_pos : 0 < ε' * μ := mul_pos hε'_pos hμ_pos
          linarith
        have hTp_sub_U : Tplus ⊆ U := Finset.Subset.trans hTp_sub_T (Finset.filter_subset _ U)
        let U' : Finset (Fin m) := U \ Tplus
        set t : ℝ := (Tplus.card : ℝ) / (m : ℝ)
        have ht_pos : 0 < t := div_pos (by exact_mod_cast hTp_ne.card_pos) hm_r
        have ht_le_α : t ≤ α := by
          have hle : (Tplus.card : ℝ) ≤ (T.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hTp_sub_T
          exact (div_le_iff₀ hm_r).mpr (le_trans hle hT_card)
        set D' : ℝ := 1 - (U'.card : ℝ) / (m : ℝ)
        have hD'_eq : D' = D + t := by
          have hcard' : (U'.card : ℝ) = (U.card : ℝ) - (Tplus.card : ℝ) := by
            rw [Finset.card_sdiff_of_subset hTp_sub_U, Nat.cast_sub (Finset.card_le_card hTp_sub_U)]
          dsimp [D', D, t]; rw [hcard', sub_div]; ring
        have hD'_lt_bud : D' < η_stop + α := by linarith
        have hH'_ub : ∀ w' ∈ boxPolytope U' α,
            F_sh A lam_plus w' ≤
              (1 / 2) * α ^ 2 * C_init * ρ' * Real.exp (-ε' * D' / α) := by
          rw [hD'_eq]
          exact peeling_caseA_step_decay_general hm_pos A hAsymm lam_plus hspec hε'_pos hα_pos ht_pos
            U Tplus w hw hH_pos (hH_ub w hw) hcaseA hkkt_pos hkkt_sat hTp_sub_T
            (fun i hi => (Finset.mem_filter.mp hi).2) rfl
        by_cases hD'_lt : D' < η_stop
        · have hcard_lt : U'.card < k := by
            have h : U'.card = U.card - Tplus.card := Finset.card_sdiff_of_subset hTp_sub_U
            have hTp_pos : 0 < Tplus.card := hTp_ne.card_pos
            have hle : Tplus.card ≤ U.card := Finset.card_le_card hTp_sub_U
            omega
          exact ih U'.card hcard_lt U' rfl hD'_lt hH'_ub
        · exfalso
          push Not at hD'_lt
          rcases hsubset_info U' hD'_lt_bud.le with ⟨hU'_pos, hU'_gt_α, _⟩
          have hdU'_halt : c_halt * ρ' < shiftedDensity A lam_plus U' :=
            hfloor_halt U' hD'_lt hD'_lt_bud
          have hvU'_mem := uniformVec_mem_boxPolytope U' α hα_pos.le hU'_pos hU'_gt_α.le
          have hUb_v := hH'_ub _ hvU'_mem
          rw [F_sh_uniform_eq A lam_plus α U' hm_pos hU'_pos] at hUb_v
          have hexp_le : Real.exp (-ε' * D' / α) ≤ Real.exp (-ε' * η_stop / α) := by
            apply Real.exp_le_exp.mpr
            have h1 : -ε' * D' ≤ -ε' * η_stop := by nlinarith
            exact div_le_div_of_nonneg_right h1 hα_pos.le
          have hfac_pos : 0 < (1 / 2) * α ^ 2 := by positivity
          have h1 : (1 / 2) * α ^ 2 * shiftedDensity A lam_plus U' ≤
              (1 / 2) * α ^ 2 * (C_init * Real.exp (-ε' * η_stop / α) * ρ') := by
            have h2 := mul_le_mul_of_nonneg_left hexp_le
              (by positivity : 0 ≤ (1 / 2) * α ^ 2 * C_init * ρ')
            linarith
          have hd_ub : shiftedDensity A lam_plus U' ≤
              C_init * Real.exp (-ε' * η_stop / α) * ρ' :=
            le_of_mul_le_mul_left h1 hfac_pos
          have hcontra_ρ : C_init * Real.exp (-ε' * η_stop / α) * ρ' ≤ c_halt * ρ' :=
            mul_le_mul_of_nonneg_right hcontra hρ'_pos.le
          linarith
  refine hind m Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]) ?_ ?_
  · rw [Finset.card_univ, Fintype.card_fin, div_self hm_r.ne', sub_self]
    exact hη_pos
  · intro w hw
    have hD0 : (1 : ℝ) - ((Finset.univ : Finset (Fin m)).card : ℝ) / (m : ℝ) = 0 := by
      rw [Finset.card_univ, Fintype.card_fin, div_self hm_r.ne', sub_self]
    rw [hD0]
    simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
    exact hinit w hw

/-- **Proposition 1.2 (Shift Removal for Three-Zone Decoupled-Budget Peeling).** -/
theorem decoupled_peeling_shift_removal_two_floor {m : ℕ} (hm : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) (hAle1 : ∀ i j, A i j ≤ 1)
    (lam_plus ε' α η_stop C_init c_mid c_act c_halt c_deg ρ' : ℝ)
    (hlam : 0 ≤ lam_plus) (hspec : OneSidedSpectralBound A lam_plus)
    (hε'_pos : 0 < ε')
    (hα_pos : 0 < α) (hη_pos : 0 < η_stop)
    (hbudget : η_stop + 2 * α < 1)
    (hρ'_pos : 0 < ρ')
    (hc_mid_pos : 0 < c_mid)
    (_hc_deg_pos : 0 < c_deg) (hc_deg_le : c_deg ≤ c_act / (1 + ε'))
    (hinit : ∀ w ∈ boxPolytope Finset.univ α,
      F_sh A lam_plus w ≤ (1 / 2) * α ^ 2 * C_init * ρ')
    (hfloor_mid : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ η_stop + α →
      c_mid * ρ' < shiftedDensity A lam_plus S)
    (hfloor_act : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) < η_stop →
      c_act * ρ' < shiftedDensity A lam_plus S)
    (hfloor_halt : ∀ S : Finset (Fin m),
      η_stop ≤ 1 - (S.card : ℝ) / (m : ℝ) →
      1 - (S.card : ℝ) / (m : ℝ) < η_stop + α →
      c_halt * ρ' < shiftedDensity A lam_plus S)
    (hcontra : C_init * Real.exp (-ε' * η_stop / α) ≤ c_halt)
    (hκ_shift : lam_plus / ((m : ℝ) * ρ') ≤ (1 / 10) * ε' * c_deg * α) :
    ∃ (w : Fin m → ℝ) (d_min : ℝ),
      (∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i : Fin m, w i = α * (m : ℝ)) ∧
      (c_deg * α * ρ' * (m : ℝ) < d_min) ∧
      (d_min ≤ α * (m : ℝ)) ∧
      (∀ i : Fin m, 0 < w i →
        d_min ≤ matVec A w i ∧ matVec A w i ≤ (1 + (11 / 10 : ℝ) * ε') * d_min) := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  rcases decoupled_peeling_halting_two_floor hm A hAsymm lam_plus ε' α η_stop C_init
      c_mid c_act c_halt ρ' hspec hε'_pos hα_pos hη_pos hbudget hρ'_pos hc_mid_pos
      hinit hfloor_mid hfloor_act hfloor_halt hcontra with
    ⟨w, d_min, hw_box, hw_sum, hd_lb, hreg_sh⟩
  have hd_cdeg : c_deg * α * ρ' * (m : ℝ) < d_min := by
    have hfac : 0 < α * ρ' * (m : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hc_deg_le hfac.le
    linarith
  have hd_le_αm : d_min ≤ α * (m : ℝ) := by
    have hex : ∃ i : Fin m, 0 < w i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin m, w i = 0 :=
        Finset.sum_eq_zero (fun i _ => le_antisymm (hall i) (hw_box i).1)
      linarith [mul_pos hα_pos hm_r, hw_sum]
    rcases hex with ⟨i, hwi⟩
    have hge := (hreg_sh i hwi).1
    rw [matVec_shiftedMat] at hge
    have hAw_le : matVec A w i ≤ α * (m : ℝ) := by
      unfold matVec
      calc ∑ j : Fin m, A i j * w j
          ≤ ∑ j : Fin m, 1 * w j :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hAle1 i j) (hw_box j).1)
        _ = α * (m : ℝ) := by simp [hw_sum]
    have hlamw : 0 ≤ lam_plus * w i := mul_nonneg hlam (hw_box i).1
    linarith
  have hlam_ratio : lam_plus ≤ ((1 / 10 : ℝ) * ε') * d_min := by
    have hlam_ub : lam_plus ≤ (1 / 10) * ε' * c_deg * α * ((m : ℝ) * ρ') :=
      (div_le_iff₀ (mul_pos hm_r hρ'_pos)).mp hκ_shift
    have hmul : (1 / 10 : ℝ) * ε' * (c_deg * α * ρ' * (m : ℝ)) =
        (1 / 10) * ε' * c_deg * α * ((m : ℝ) * ρ') := by ring
    nlinarith
  refine ⟨w, d_min, hw_box, hw_sum, hd_cdeg, hd_le_αm, ?_⟩
  intro i hwi
  rcases hreg_sh i hwi with ⟨hlo, hhi⟩
  rw [matVec_shiftedMat] at hlo hhi
  have hlamw_nonneg : 0 ≤ lam_plus * w i := mul_nonneg hlam (hw_box i).1
  have hlamw_le : lam_plus * w i ≤ lam_plus := by
    calc lam_plus * w i ≤ lam_plus * 1 := mul_le_mul_of_nonneg_left (hw_box i).2 hlam
      _ = lam_plus := mul_one _
  exact ⟨by linarith, by linarith⟩

end DecoupledBudgetPeeling

end M1SpecAKS
