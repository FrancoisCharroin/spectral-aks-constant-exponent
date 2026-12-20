import M1SpecAKS.Interlacing
import M1SpecAKS.DensityIncrement
import M1SpecAKS.ScaleTransfer

/-!
# Constant-Exponent One-Sided Spectral AKS: Theorems G3-1, G3-3, and G3-2

Unconditional end-to-end finite-graph proofs on `SimpleGraph (Fin n)` with `Fintype.card`,
ZERO `sorry`, ZERO custom axioms, and non-vacuous explicit thresholds:

1. **Theorem G3-1 (`E_0 = 2`):**
   - `theorem_g3_1_dense_nonasymptotic`: `f^+(G, 1+ε) > (ε / (92 ln(40/ε))) p^2 n`
   - `theorem_g3_1_zero_increment`: zero-increment (`k = 0`) refinement from `d(G[S]) ≤ 2 d(G)`
     on `|S| ≥ (1/4) n` yielding `|R| > (ε / (92 ln(40/ε))) n`
   - `theorem_g3_1_sparse_dichotomy`, `theorem_g3_1_sparse_unconditional`,
     `theorem_g3_1_beta_half`: `ε`-independent sparse `f(G, 1+ε) ≥ n^{(1/4) β}`
     (explicitly `n^{1/8}` at `β = 1/2`) for all `ε ∈ (0, 1]`, `β ∈ (0, 1]`, `n ≥ n1_g3_1 ε β`.

2. **Theorem G3-3 (`E_0 < 23`, Lean Drop-In using ONLY `lemma2_1_unconditional_closed_form`):**
   - `theorem_g3_3_dense_nonasymptotic`: `f^+(G, 1+ε) > (ε / (37 ln(16/ε))) p^{23} n`
   - `theorem_g3_3_sparse_dichotomy`, `theorem_g3_3_sparse_unconditional`:
     `ε`-independent sparse `f(G, 1+ε) ≥ n^{β / 35}` for all `ε ∈ (0, 1]`, `β ∈ (0, 1]`,
     `n ≥ n1_g3_3 ε β`.

3. **Theorem G3-2 (`E_0 = 1 + δ` for arbitrary `δ ∈ (0, 1]`):**
   - `theorem_g3_2_dense_nonasymptotic`:
     `f^+(G, 1+ε) > (ε γ_0 / (25 ln(512 / (3 ε γ_0)))) p^{1+δ} n` where `γ_0 = 4^{-(1+δ)/δ}`
   - `theorem_g3_2_sparse_dichotomy`, `theorem_g3_2_sparse_unconditional`:
     `ε`-independent sparse `f(G, 1+ε) ≥ n^{min(β, 1/2) - δ'}` for all `ε ∈ (0, 1]`,
     `β ∈ (0, 1]`, `δ' > 0`, `n ≥ n1_g3_2 ε δ'`.
-/

open Finset BigOperators

namespace M1SpecAKS

section SharedHelpers

/-- Shared Turán sparse-branch extraction: if `d(G) < n^(-a)` and `1 + n^(-(1-a)) ≤ n^(a - a')`,
then `G` contains an independent set `I` with `|I| ≥ n^(a')`. -/
lemma turan_beats_target {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {a a' : ℝ}
    (hd_lt : combDensity G Finset.univ < (n : ℝ) ^ (-a))
    (hcase1 : 1 + (n : ℝ) ^ (-(1 - a)) ≤ (n : ℝ) ^ (a - a')) :
    ∃ I : Finset (Fin n), IsIndepSet G I ∧ (n : ℝ) ^ a' ≤ (I.card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rcases turan_indep_set G hn with ⟨I, hI_ind, hI_turan⟩
  have hd0 : 0 ≤ combDensity G Finset.univ := combDensity_nonneg G Finset.univ (by simpa using hn)
  have hden_lt : ((n : ℝ) - 1) * combDensity G Finset.univ + 1 < (n : ℝ) ^ (1 - a) + 1 := by
    have h1 : ((n : ℝ) - 1) * combDensity G Finset.univ ≤ (n : ℝ) * combDensity G Finset.univ := by
      nlinarith
    have h2 : (n : ℝ) * combDensity G Finset.univ < (n : ℝ) * (n : ℝ) ^ (-a) :=
      mul_lt_mul_of_pos_left hd_lt hn_pos
    have h3 : (n : ℝ) * (n : ℝ) ^ (-a) = (n : ℝ) ^ (1 - a) := by
      conv_rhs => rw [show (1 - a : ℝ) = 1 + (-a) by ring]
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    linarith
  have hden_pos : 0 < ((n : ℝ) - 1) * combDensity G Finset.univ + 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hturan_gt : (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ≤ (I.card : ℝ) :=
    le_trans (div_le_div_of_nonneg_left hn_pos.le hden_pos hden_lt.le) hI_turan
  have hna'_le : (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hcase1
      (Real.rpow_pos_of_pos hn_pos (1 - a + a')).le
    have hlhs : (1 + (n : ℝ) ^ (-(1 - a))) * (n : ℝ) ^ (1 - a + a') =
        (n : ℝ) ^ a' * ((n : ℝ) ^ (1 - a) + 1) := by
      rw [add_mul, one_mul, ← Real.rpow_add hn_pos]
      have h1 : -(1 - a) + (1 - a + a') = a' := by ring
      have h2 : (n : ℝ) ^ (1 - a + a') = (n : ℝ) ^ a' * (n : ℝ) ^ (1 - a) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [h1, h2]; ring
    have hrhs : (n : ℝ) ^ (a - a') * (n : ℝ) ^ (1 - a + a') = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      have h1 : (a - a') + (1 - a + a') = 1 := by ring
      rw [h1, Real.rpow_one]
    linarith
  exact ⟨I, hI_ind, le_trans hna'_le hturan_gt⟩

/-- Shared `log(2 n + 1) < (c / β) * log(3 x)` bound when `n = x^(c / β)`, `1 < x`, `1 < c / β`. -/
lemma log_two_n_add_one_lt_mul_log_three_x {n_r x s : ℝ}
    (hx_gt1 : 1 < x) (hn_ge2 : 2 ≤ n_r) (hs_gt1 : 1 < s) (hn_eq : n_r = x ^ s) :
    Real.log (2 * n_r + 1) < s * Real.log (3 * x) := by
  have hx_pos : 0 < x := by linarith
  have hn_pos : 0 < n_r := by linarith
  have h1 : Real.log (2 * n_r + 1) < Real.log (3 * n_r) :=
    Real.log_lt_log (by linarith) (by linarith)
  have h2 : Real.log (3 * n_r) = Real.log 3 + s * Real.log x := by
    rw [Real.log_mul (by norm_num) hn_pos.ne', hn_eq, Real.log_rpow hx_pos]
  have h3 : s * Real.log (3 * x) = s * Real.log 3 + s * Real.log x := by
    rw [Real.log_mul (by norm_num) hx_pos.ne']; ring
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith [mul_lt_mul_of_pos_right hs_gt1 hlog3_pos]

/-- Reindex discrete cap from `G` on `U` to `inducedFinGraph G U`. -/
lemma discrete_cap_inducedFinGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) {γ_0 ε_0 : ℝ}
    (hdiscU : ∀ S : Finset (Fin n), S ⊆ U → γ_0 * (U.card : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G S : ℝ) ≤
        (1 + ε_0) * combDensity G U * ((S.card : ℝ) * ((S.card : ℝ) - 1))) :
    ∀ S : Finset (Fin U.card), γ_0 * (U.card : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount (inducedFinGraph G U) S : ℝ) ≤
        (1 + ε_0) * combDensity (inducedFinGraph G U) Finset.univ *
          ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
  intro S hS_size
  rw [doubleEdgeCount_liftSubset G U S, combDensity_inducedFinGraph G U, ← liftSubset_card U S]
  exact hdiscU (liftSubset U S) (liftSubset_subset U S) (by rwa [liftSubset_card U S])

end SharedHelpers

/-! ## Part A: Theorem G3-1 (Sharp Constant Exponent `E_0 = 2`) -/

section TheoremG3_1

/-- Locked sparse constant `M_2(ε, β) = 925000 ln(40/ε) / (β ε^3)` for Theorem G3-1(b). -/
noncomputable def M2_g3_1 (ε β : ℝ) : ℝ :=
  925000 * Real.log (40 / ε) / (β * ε ^ 3)

/-- Locked sparse threshold `n_1(ε, β) = (2 M_2 ln(6 M_2))^(5 / (2 β))` for Theorem G3-1(b). -/
noncomputable def n1_g3_1 (ε β : ℝ) : ℝ :=
  (2 * M2_g3_1 ε β * Real.log (6 * M2_g3_1 ε β)) ^ (5 / (2 * β))

lemma log_40_bounds : (18 / 5 : ℝ) < Real.log 40 ∧ Real.log 40 < 4 := by
  constructor
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have h5 : Real.exp (18 / 5 : ℝ) ^ 5 < (40 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul]
      have h18 : (5 : ℕ) * (18 / 5 : ℝ) = 18 := by norm_num
      rw [h18]
      have he18 : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he18]
      have h1 : Real.exp 1 ^ 18 < (30 / 11 : ℝ) ^ 18 :=
        pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
      have h2 : (30 / 11 : ℝ) ^ 18 < (40 : ℝ) ^ 5 := by norm_num
      linarith
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) h5
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hgt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have h1 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have h2 : (40 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
    linarith

lemma g3_1_exponent_eq_two : Real.log (1 / (1 / 4 : ℝ)) / Real.log (1 + 1) = 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have h2 : (1 + 1 : ℝ) = 2 := by norm_num
  rw [h4, h2, Real.log_pow]
  field_simp [hlog2.ne']
  norm_num

/-- Exact Hoeffding tail bound for Theorem G3-1: `(9/32) m^2 exp(-m/72) ≤ 1/20` for `m ≥ 1400`. -/
lemma g3_1_tail_bound {m_r : ℝ} (hm : 1400 ≤ m_r) :
    ((1 / 4 : ℝ) / (1 / 3)) ^ 2 * (m_r ^ 2 / 2) *
      Real.exp (-2 * ((1 / 3 : ℝ) - 1 / 4) ^ 2 * m_r) ≤ 1 / 20 := by
  set t : ℝ := m_r / 72
  have ht_ge : 175 / 9 ≤ t := by dsimp [t]; linarith
  have ht_pos : 0 < t := by linarith
  -- t^2 * exp(-t / 6) ≤ 144 via exp(t / 12) ≥ t / 12
  have hpart1 : t ^ 2 * Real.exp (-t / 6) ≤ 144 := by
    have h1 : t / 12 ≤ Real.exp (t / 12) := by
      have := Real.add_one_le_exp (t / 12); linarith
    have h2 : (t / 12) ^ 2 ≤ Real.exp (t / 12) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hsq : Real.exp (t / 12) ^ 2 = Real.exp (t / 6) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq] at h2
    have hneg : Real.exp (-t / 6) = (Real.exp (t / 6))⁻¹ := by
      rw [show (-t / 6 : ℝ) = -(t / 6) by ring, Real.exp_neg]
    rw [hneg, inv_eq_one_div, mul_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  -- exp(-(5/6) t) ≤ exp(-16) < 1 / (29160 * 144)
  have hpart2 : Real.exp (-(5 / 6) * t) ≤ 1 / (29160 * 144) := by
    have h56 : (16 : ℝ) ≤ (5 / 6) * t := by linarith
    have hexp16 : (29160 * 144 : ℝ) < Real.exp 16 := by
      have hgt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h16 : Real.exp 16 = Real.exp 1 ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h16]
      have h1 : (2.718 : ℝ) ^ 16 < Real.exp 1 ^ 16 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      have h2 : (29160 * 144 : ℝ) < (2.718 : ℝ) ^ 16 := by norm_num
      linarith
    have hle1 : Real.exp (-(5 / 6) * t) ≤ Real.exp (-16) := Real.exp_le_exp.mpr (by linarith)
    have hle2 : Real.exp (-16) ≤ 1 / (29160 * 144) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp16.le
    linarith
  have hexp_split : Real.exp (-2 * ((1 / 3 : ℝ) - 1 / 4) ^ 2 * m_r) =
      Real.exp (-t / 6) * Real.exp (-(5 / 6) * t) := by
    rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have hcoeff : ((1 / 4 : ℝ) / (1 / 3)) ^ 2 * (m_r ^ 2 / 2) = 1458 * t ^ 2 := by
    dsimp [t]; ring
  rw [hcoeff, hexp_split]
  have hprod : (t ^ 2 * Real.exp (-t / 6)) * Real.exp (-(5 / 6) * t) ≤
      144 * (1 / (29160 * 144)) :=
    mul_le_mul hpart1 hpart2 (Real.exp_pos _).le (by norm_num)
  have hcalc : 1458 * (144 * (1 / (29160 * 144 : ℝ))) = 1 / 20 := by norm_num
  linarith [mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 1458)]

/-- Core extraction for Theorem G3-1 (`E_0 = 2`): from discrete cap `2 e(S) ≤ 2 p' |S|(|S|-1)`
on `|S| ≥ m/4` and `m ≥ 1400`, extracts `(1 + ε)`-nearly regular `R` with `δ(G'[R]) ≥ 1` and
`|R| > (ε / (92 ln(40/ε))) m`. -/
theorem g3_1_core_extract {m n : ℕ} (hmn : m ≤ n)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {ε Λ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G') Λ)
    (hm_ge : (1400 : ℝ) ≤ (m : ℝ))
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hdisc : ∀ S : Finset (Fin m), (1 / 4 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        2 * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)))
    (hΛ : Λ ≤ ε ^ 2 / (19200 * Real.log (40 / ε)) *
      (((m : ℝ) - 1) * combDensity G' Finset.univ))
    (hround : 185000 * Real.log (40 / ε) / ε ^ 3 * Real.log (2 * (n : ℝ) + 1) ≤
      ((m : ℝ) - 1) * combDensity G' Finset.univ) :
    ∃ R : Finset (Fin m),
      IsNearlyRegular G' R (1 + ε) ∧
      HasPosMinDeg G' R ∧
      ε / (92 * Real.log (40 / ε)) * (m : ℝ) < (R.card : ℝ) := by
  have hm_ge2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog40 := log_40_bounds
  have hlog_ge : Real.log 40 ≤ Real.log (40 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hlog_pos : 0 < Real.log (40 / ε) := by linarith
  set α : ℝ := ε / (80 * Real.log (40 / ε))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < 1 / 100 := by
    dsimp [α]; rw [div_lt_iff₀ (by positivity)]
    nlinarith [hlog40.1]
  have hdisc' : ∀ S : Finset (Fin m), (1 / 4 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + (1 : ℝ)) * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    intro S hS; have h := hdisc S hS; linarith
  set p' : ℝ := combDensity G' Finset.univ
  set ρ' : ℝ := quadDensity G' Finset.univ
  have hmρ'_eq : (m : ℝ) * ρ' = ((m : ℝ) - 1) * p' := by
    dsimp [ρ', p']
    have h := quadDensity_eq_combDensity G' Finset.univ (by simpa using hm_ge2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [h]; field_simp
  have hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, adjMat G' i j) / ((m : ℝ) ^ 2) := by
    dsimp [ρ', quadDensity]
    rw [Fintype.card_fin, doubleEdgeCount_cast_eq_sum_adjMat]
  have hρ'_pos : 0 < ρ' := by
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have : 0 < (m : ℝ) * ρ' := by rw [hmρ'_eq]; exact mul_pos hm1 hp'_pos
    nlinarith
  have hκ_le : Λ / ((m : ℝ) * ρ') ≤ 1 / 10000 := by
    rw [hmρ'_eq, div_le_iff₀ (mul_pos (by linarith) hp'_pos)]
    have hcoeff : ε ^ 2 / (19200 * Real.log (40 / ε)) ≤ 1 / 10000 := by
      rw [div_le_iff₀ (by positivity)]
      have hεsq : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith [hlog40.1]
    have hfac : 0 ≤ ((m : ℝ) - 1) * p' := mul_nonneg (by linarith) hp'_pos.le
    exact le_trans hΛ (mul_le_mul_of_nonneg_right hcoeff hfac)
  -- Uniform Shifted B-W2 floor > 0.14 = 7/50 at u = 2/5 = 0.40 on η ∈ [0, 0.06]
  have hfloor : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ 1 / 20 + α →
      HasFractionalCap (adjMat G') (1 / 3) ((1 + 1 + 1 / 20) * ρ') →
      (7 / 50 : ℝ) * ρ' < shiftedDensity (adjMat G') Λ S := by
    intro S hη_le hcapS
    set η : ℝ := 1 - (S.card : ℝ) / (m : ℝ)
    have hη_le06 : η ≤ 6 / 100 := by dsimp [η]; linarith
    have hS_pos : 0 < S.card := by
      have h1 : (94 / 100 : ℝ) ≤ (S.card : ℝ) / (m : ℝ) := by dsimp [η] at hη_le06; linarith
      have h2 : (0 : ℝ) < (S.card : ℝ) := by
        have := (le_div_iff₀ hm_r).mp h1; linarith
      exact_mod_cast h2
    have hS_le : S.card ≤ m := by
      have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
    rcases hS_le.eq_or_lt with hSm | hS_lt
    · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rwa [Fintype.card_fin])
      rw [hSuniv]
      have hdiv := shiftedDensity_univ_div hm_pos (adjMat G') Λ ρ' hρ'_def hρ'_pos
      have hgt : (7 / 50 : ℝ) < shiftedDensity (adjMat G') Λ Finset.univ / ρ' := by linarith
      exact (lt_div_iff₀ hρ'_pos).mp hgt
    · have hcap' : HasFractionalCap (adjMat G') (1 / 3) ((1 + (21 / 20 : ℝ)) * ρ') := by
        convert hcapS using 2; norm_num
      have hmaster := lemma2_1_master_family hm_pos (adjMat G') (adjMat_symm G') (adjMat_nonneg G')
        Λ (1 / 3) (21 / 20) hspec.1 ρ' hρ'_def hρ'_pos hcap' S hS_pos hS_lt (2 / 5)
        (by dsimp [η] at hη_le06; linarith) (by norm_num) (by norm_num)
      dsimp only at hmaster
      have hη_pos : 0 < η := by
        have hlt : (S.card : ℝ) < (m : ℝ) := by exact_mod_cast hS_lt
        have : (S.card : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_r).mpr hlt
        dsimp [η]; linarith
      have h1η_ge : (94 / 100 : ℝ) ≤ 1 - η := by linarith
      have hnum_ge : (34 / 94 : ℝ) - (1 + 21 / 20) * (2 / 5) ^ 2 ≤
          ((2 / 5 : ℝ) - η) / (1 - η) - (1 + 21 / 20) * (2 / 5) ^ 2 := by
        have h1 : (34 / 94 : ℝ) ≤ ((2 / 5 : ℝ) - η) / (1 - η) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        linarith
      have hden_pos : 0 < ((2 / 5 : ℝ) - η) * (1 - 2 / 5) := by linarith only [hη_le06]
      have hden_le : ((2 / 5 : ℝ) - η) * (1 - 2 / 5) ≤ (24 / 100 : ℝ) := by linarith only [hη_pos]
      have hmain_ge : ((34 / 94 : ℝ) - (1 + 21 / 20) * (2 / 5) ^ 2) / (24 / 100) ≤
          (((2 / 5 : ℝ) - η) / (1 - η) - (1 + 21 / 20) * (2 / 5) ^ 2) /
            (((2 / 5 : ℝ) - η) * (1 - 2 / 5)) := by
        have hnum_pos : (0 : ℝ) < (34 / 94 : ℝ) - (1 + 21 / 20) * (2 / 5) ^ 2 := by norm_num
        calc ((34 / 94 : ℝ) - (1 + 21 / 20) * (2 / 5) ^ 2) / (24 / 100)
            ≤ ((34 / 94 : ℝ) - (1 + 21 / 20) * (2 / 5) ^ 2) / (((2 / 5 : ℝ) - η) * (1 - 2 / 5)) :=
              div_le_div_of_nonneg_left hnum_pos.le hden_pos hden_le
          _ ≤ (((2 / 5 : ℝ) - η) / (1 - η) - (1 + 21 / 20) * (2 / 5) ^ 2) /
                (((2 / 5 : ℝ) - η) * (1 - 2 / 5)) :=
              div_le_div_of_nonneg_right hnum_ge hden_pos.le
      have hκ_term : Λ / ((m : ℝ) * ρ') / (1 - η) ≤ (1 / 10000) / (94 / 100) := by
        have hκ0 : 0 ≤ Λ / ((m : ℝ) * ρ') := div_nonneg hspec.1 (mul_pos hm_r hρ'_pos).le
        calc Λ / ((m : ℝ) * ρ') / (1 - η)
            ≤ (1 / 10000) / (1 - η) := div_le_div_of_nonneg_right hκ_le (by linarith)
          _ ≤ (1 / 10000) / (94 / 100) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1η_ge
      have hnum_check : (7 / 50 : ℝ) <
          ((34 / 94 : ℝ) - (1 + 21 / 20) * (2 / 5) ^ 2) / (24 / 100) -
          (1 / 10000) / (94 / 100) := by norm_num
      have hgt : (7 / 50 : ℝ) < shiftedDensity (adjMat G') Λ S / ρ' := by linarith
      exact (lt_div_iff₀ hρ'_pos).mp hgt
  -- Boosted Case A decay contradiction: C_init * exp(-2 ln(40/ε)) < 0.106 < 0.14
  have hcontra : (1 + ((1 / 3 : ℝ) * (1 - α) / (α * (1 - 1 / 3))) * (1 + 1 / 20)) *
      Real.exp (-(ε / 2) * (1 / 20) / α) ≤ 7 / 50 := by
    have hexp_eq : Real.exp (-(ε / 2) * (1 / 20) / α) = (ε / 40) ^ 2 := by
      have harg : -(ε / 2) * (1 / 20) / α = -((2 : ℕ) : ℝ) * Real.log (40 / ε) := by
        dsimp [α]; field_simp [hε0.ne', hlog_pos.ne']; ring
      rw [harg, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity),
          inv_eq_one_div, div_pow, one_div_div, div_pow]
    rw [hexp_eq]
    have hC_le : 1 + ((1 / 3 : ℝ) * (1 - α) / (α * (1 - 1 / 3))) * (1 + 1 / 20) ≤
        1 + 42 * Real.log (40 / ε) / ε := by
      have h1 : (1 / 3 : ℝ) * (1 - α) / (α * (1 - 1 / 3)) * (1 + 1 / 20) =
          (21 / 40 : ℝ) * (1 - α) / α := by field_simp [hα_pos.ne']; ring
      have h2 : (21 / 40 : ℝ) * (1 - α) / α ≤ (21 / 40 : ℝ) / α := by
        exact div_le_div_of_nonneg_right (by linarith) hα_pos.le
      have h3 : (21 / 40 : ℝ) / α = 42 * Real.log (40 / ε) / ε := by
        dsimp [α]; field_simp [hε0.ne', hlog_pos.ne']; ring
      linarith
    have hmul_log : ε * Real.log (40 / ε) ≤ Real.log 40 :=
      mul_log_div_le_log (by linarith [exp_one_lt_30_div_11]) hε0 hε1
    have h1 : (1 + 42 * Real.log (40 / ε) / ε) * (ε / 40) ^ 2 =
        (ε ^ 2 + 42 * (ε * Real.log (40 / ε))) / 1600 := by
      field_simp [hε0.ne']; ring
    have hprod : (1 + ((1 / 3 : ℝ) * (1 - α) / (α * (1 - 1 / 3))) * (1 + 1 / 20)) * (ε / 40) ^ 2 ≤
        (1 + 42 * Real.log (40 / ε) / ε) * (ε / 40) ^ 2 :=
      mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
    have hεsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
    linarith only [hprod, h1, hεsq, hmul_log, hlog40.2]
  have hΛ' : Λ ≤ (1 / 20) * ε * (1 / 12) * α * (((m : ℝ) - 1) * combDensity G' Finset.univ) := by
    have heq : (1 / 20 : ℝ) * ε * (1 / 12) * α = ε ^ 2 / (19200 * Real.log (40 / ε)) := by
      dsimp [α]; ring
    rw [heq]; exact hΛ
  have hround' : Real.log (2 * (n : ℝ) + 1) ≤
      (ε ^ 2 / 192) * (1 / 12) * α * (((m : ℝ) - 1) * combDensity G' Finset.univ) := by
    have h1 : (ε ^ 2 / 192) * (1 / 12) * α = ε ^ 3 / (184320 * Real.log (40 / ε)) := by
      dsimp [α]; ring
    rw [h1]
    have hmul := mul_le_mul_of_nonneg_left hround
      (by positivity : 0 ≤ ε ^ 3 / (185000 * Real.log (40 / ε)))
    have hlhs : ε ^ 3 / (185000 * Real.log (40 / ε)) *
        (185000 * Real.log (40 / ε) / ε ^ 3 * Real.log (2 * (n : ℝ) + 1)) =
        Real.log (2 * (n : ℝ) + 1) := by field_simp [hε0.ne', hlog_pos.ne']
    have hcoeff : ε ^ 3 / (185000 * Real.log (40 / ε)) ≤ ε ^ 3 / (184320 * Real.log (40 / ε)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hlog_pos])
    have hmp_pos : 0 ≤ ((m : ℝ) - 1) * combDensity G' Finset.univ :=
      mul_nonneg (by linarith only [hm_ge]) hp'_pos.le
    exact le_trans (by linarith only [hmul, hlhs]) (mul_le_mul_of_nonneg_right hcoeff hmp_pos)
  rcases core_extract_decoupled hm_ge2 hmn G' hε0 hε1 hspec hp'_pos
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 3) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1) hdisc' (g3_1_tail_bound hm_ge) hα_pos (by linarith only [hα_lt])
      (by norm_num : (0 : ℝ) < 1 / 20) (by linarith only [hα_lt]) (by norm_num) (by norm_num)
      (by rw [le_div_iff₀ (by linarith only [hε0])]; linarith only [hε1]) hfloor hcontra hΛ' hround' with
    ⟨R, hR_reg, hR_pos, hR_card⟩
  refine ⟨R, hR_reg, hR_pos, ?_⟩
  have h1 : ε / (92 * Real.log (40 / ε)) * (m : ℝ) ≤ (1 - ε / 8) * α * (m : ℝ) := by
    have h78 : (7 / 8 : ℝ) ≤ 1 - ε / 8 := by linarith
    have hcoeff : ε / (92 * Real.log (40 / ε)) ≤ (7 / 8 : ℝ) * α := by
      dsimp [α]
      rw [show (7 / 8 : ℝ) * (ε / (80 * Real.log (40 / ε))) =
          7 * ε / (640 * Real.log (40 / ε)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < ε * Real.log (40 / ε) := mul_pos hε0 hlog_pos
      linarith only [hpos]
    have h2 : (7 / 8 : ℝ) * α ≤ (1 - ε / 8) * α := mul_le_mul_of_nonneg_right h78 hα_pos.le
    exact mul_le_mul_of_nonneg_right (le_trans hcoeff h2) hm_r.le
  linarith

/-- **Theorem G3-1(a) (Dense / Fixed-`p` Non-Asymptotic, Sharp Constant Exponent `E_0 = 2`).**
Unconditional on `SimpleGraph (Fin n)`: under `λ_max(PAP) ≤ Λ`, `d(G) ≥ p > 0`, `m_lb = p^2 n ≥ 1400`,
`Λ ≤ (ε^2 / (19200 ln(40/ε))) (m_lb - 1)`, and `(185000 ln(40/ε) / ε^3) ln(2n+1) ≤ m_lb - 1`,
there exists a `(1 + ε)`-nearly regular induced subgraph `G[R]` with `δ(G[R]) ≥ 1` and
`|R| > (ε / (92 ln(40/ε))) p^2 n`. -/
theorem theorem_g3_1_dense_nonasymptotic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {ε p Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p)
    (hspec : CenteredSpectralCap (adjMat G) Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm_ge : (1400 : ℝ) ≤ p ^ 2 * (n : ℝ))
    (hΛ : Λ ≤ ε ^ 2 / (19200 * Real.log (40 / ε)) * (p ^ 2 * (n : ℝ) - 1))
    (hround : 185000 * Real.log (40 / ε) / ε ^ 3 * Real.log (2 * (n : ℝ) + 1) ≤
      p ^ 2 * (n : ℝ) - 1) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      ε / (92 * Real.log (40 / ε)) * p ^ 2 * (n : ℝ) < (R.card : ℝ) := by
  have hp_rpow : p ^ (Real.log (1 / (1 / 4 : ℝ)) / Real.log (1 + 1)) = p ^ 2 := by
    rw [g3_1_exponent_eq_two, Real.rpow_two]
  have hmlb_2g : 2 / (1 / 4 : ℝ) ≤
      p ^ (Real.log (1 / (1 / 4 : ℝ)) / Real.log (1 + 1)) * (n : ℝ) := by
    rw [hp_rpow]; linarith
  rcases lemma3_1_density_increment G hn hp0 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      (by norm_num : (0 : ℝ) < 1) (by norm_num) hdG hmlb_2g with
    ⟨k, ch, _, _, _, _, hinv, hdiscU⟩
  let U : Finset (Fin n) := ch ⟨k, Nat.lt_succ_self k⟩
  have hU_inv := hinv ⟨k, Nat.lt_succ_self k⟩
  rw [hp_rpow] at hU_inv
  have hm_ge_mlb : p ^ 2 * (n : ℝ) ≤ (U.card : ℝ) := hU_inv.2.2.1
  have hpU_pos : 0 < combDensity G U := lt_of_lt_of_le (by positivity) hU_inv.2.2.2.1
  have hprod_m1 : p ^ 2 * (n : ℝ) - 1 ≤ ((U.card : ℝ) - 1) * combDensity G U :=
    hU_inv.2.2.2.2.2
  have hU_le_n : U.card ≤ n := by
    have := Finset.card_le_univ U; rwa [Fintype.card_fin] at this
  let G' := inducedFinGraph G U
  have hspec' : CenteredSpectralCap (adjMat G') Λ := lemma1_1_graph_interlacing G Λ hspec U
  have hp'_eq : combDensity G' Finset.univ = combDensity G U := combDensity_inducedFinGraph G U
  have hdisc' : ∀ S : Finset (Fin U.card), (1 / 4 : ℝ) * (U.card : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        2 * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    intro S hS
    have h := discrete_cap_inducedFinGraph G U hdiscU S hS
    linarith
  have hlog_pos : 0 < Real.log (40 / ε) := by
    have h := log_40_bounds.1
    have hle : Real.log 40 ≤ Real.log (40 / ε) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have hΛ' : Λ ≤ ε ^ 2 / (19200 * Real.log (40 / ε)) *
      (((U.card : ℝ) - 1) * combDensity G' Finset.univ) := by
    rw [hp'_eq]
    exact le_trans hΛ (mul_le_mul_of_nonneg_left hprod_m1 (by positivity))
  have hround' : 185000 * Real.log (40 / ε) / ε ^ 3 * Real.log (2 * (n : ℝ) + 1) ≤
      ((U.card : ℝ) - 1) * combDensity G' Finset.univ := by
    rw [hp'_eq]; exact le_trans hround hprod_m1
  rcases g3_1_core_extract hU_le_n G' hε0 hε1 hspec' (le_trans hm_ge hm_ge_mlb)
      (by rwa [hp'_eq]) hdisc' hΛ' hround' with
    ⟨R', hR'_reg, hR'_pos, hR'_card⟩
  refine ⟨liftSubset U R', isNearlyRegular_liftSubset G U R' (1 + ε) hR'_reg,
    hasPosMinDeg_liftSubset G U R' hR'_pos, ?_⟩
  rw [liftSubset_card]
  have h1 : ε / (92 * Real.log (40 / ε)) * p ^ 2 * (n : ℝ) ≤
      ε / (92 * Real.log (40 / ε)) * (U.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_ge_mlb (by positivity : 0 ≤ ε / (92 * Real.log (40 / ε)))
    linarith
  linarith

/-- **Theorem G3-1(a) — Zero-Increment (`k = 0`) Refinement.**
From ONLY the `ε`-independent constant-scale cap `d(G[S]) ≤ 2 d(G)` on all `|S| ≥ n/4`,
extracts `|R| > (ε / (92 ln(40/ε))) n` directly without any `p^2` loss! -/
theorem theorem_g3_1_zero_increment {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε p Λ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p)
    (hspec : CenteredSpectralCap (adjMat G) Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hdisc : ∀ S : Finset (Fin n), (1 / 4 : ℝ) * (n : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G S : ℝ) ≤
        2 * combDensity G Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)))
    (hn_ge : (1400 : ℝ) ≤ (n : ℝ))
    (hΛ : Λ ≤ ε ^ 2 / (19200 * Real.log (40 / ε)) * (((n : ℝ) - 1) * p))
    (hround : 185000 * Real.log (40 / ε) / ε ^ 3 * Real.log (2 * (n : ℝ) + 1) ≤
      ((n : ℝ) - 1) * p) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      ε / (92 * Real.log (40 / ε)) * (n : ℝ) < (R.card : ℝ) := by
  have hlog_pos : 0 < Real.log (40 / ε) := by
    have h := log_40_bounds.1
    have hle : Real.log 40 ≤ Real.log (40 / ε) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have hprod : ((n : ℝ) - 1) * p ≤ ((n : ℝ) - 1) * combDensity G Finset.univ :=
    mul_le_mul_of_nonneg_left hdG (by linarith)
  have hΛ' : Λ ≤ ε ^ 2 / (19200 * Real.log (40 / ε)) *
      (((n : ℝ) - 1) * combDensity G Finset.univ) :=
    le_trans hΛ (mul_le_mul_of_nonneg_left hprod (by positivity))
  have hround' : 185000 * Real.log (40 / ε) / ε ^ 3 * Real.log (2 * (n : ℝ) + 1) ≤
      ((n : ℝ) - 1) * combDensity G Finset.univ := le_trans hround hprod
  exact g3_1_core_extract (le_refl n) G hε0 hε1 hspec hn_ge (lt_of_lt_of_le hp0 hdG)
    hdisc hΛ' hround'

/-- Analytic helper for Theorem G3-1(b) sparse dichotomy at `n ≥ n1_g3_1 ε β`. -/
lemma n1_g3_1_bounds {ε β n_r : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hn : n1_g3_1 ε β ≤ n_r) :
    let a : ℝ := (3 / 10) * β
    let a' : ℝ := (1 / 4) * β
    let p_0 : ℝ := n_r ^ (-a)
    let m_lb : ℝ := p_0 ^ 2 * n_r
    (2 ≤ n_r) ∧
    (1 + n_r ^ (-(1 - a)) ≤ n_r ^ (a - a')) ∧
    (m_lb = n_r ^ (1 - (3 / 5) * β)) ∧
    (0 < p_0) ∧
    ((1400 : ℝ) ≤ m_lb) ∧
    (n_r ^ (1 - β) ≤ ε ^ 2 / (19200 * Real.log (40 / ε)) * (m_lb - 1)) ∧
    (185000 * Real.log (40 / ε) / ε ^ 3 * Real.log (2 * n_r + 1) ≤ m_lb - 1) ∧
    (n_r ^ a' < ε / (92 * Real.log (40 / ε)) * n_r ^ ((2 : ℝ) / 5)) ∧
    (ε / (92 * Real.log (40 / ε)) * n_r ^ ((2 : ℝ) / 5) ≤
      ε / (92 * Real.log (40 / ε)) * n_r ^ (1 - (3 / 5) * β)) := by
  intro a a' p_0 m_lb
  have hlog40 := log_40_bounds
  have hlog_ge : Real.log 40 ≤ Real.log (40 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hlog_pos : 0 < Real.log (40 / ε) := by linarith
  set M : ℝ := M2_g3_1 ε β
  have hβe3_le1 : β * ε ^ 3 ≤ 1 :=
    mul_le_one₀ hβ1 (pow_nonneg hε0.le 3) (pow_le_one₀ hε0.le hε1)
  have hM_ge : 3000000 ≤ M := by
    dsimp [M, M2_g3_1]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hlog40.1]
  have hlog6M_gt10 : (10 : ℝ) < Real.log (6 * M) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
    have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    have h1 : Real.exp 1 ^ 10 < (30 / 11 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
    have h2 : (30 / 11 : ℝ) ^ 10 < 6 * 3000000 := by norm_num
    linarith
  have h2M_pos : 0 < 2 * M * Real.log (6 * M) := by positivity
  have hn_pos : 0 < n_r := by
    unfold n1_g3_1 at hn
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos h2M_pos _) hn
  set x : ℝ := n_r ^ ((2 / 5) * β)
  have hx_ge : 2 * M * Real.log (6 * M) ≤ x := by
    unfold n1_g3_1 at hn
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos h2M_pos _).le hn (by positivity : 0 ≤ (2 / 5) * β)
    rw [← Real.rpow_mul h2M_pos.le] at h1
    have hcancel : (5 / (2 * β)) * ((2 / 5) * β) = 1 := by field_simp
    rw [hcancel, Real.rpow_one] at h1
    exact h1
  have hx_gt_20M : 20 * M < x := by nlinarith
  have hx_gt_fac : 18500000 * Real.log (40 / ε) / ε ^ 3 < x := by
    have h1 : 20 * (925000 * Real.log (40 / ε) / ε ^ 3) ≤ 20 * M := by
      dsimp [M, M2_g3_1]
      have hdiv : 925000 * Real.log (40 / ε) / ε ^ 3 ≤
          925000 * Real.log (40 / ε) / (β * ε ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hlog_pos (pow_pos hε0 3)]
      linarith
    have h2 : 20 * (925000 * Real.log (40 / ε) / ε ^ 3) = 18500000 * Real.log (40 / ε) / ε ^ 3 := by
      ring
    linarith
  have hx_gt_10M : 60000000 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hn_eq_xpow : n_r = x ^ (5 / (2 * β)) := by
    dsimp [x]; rw [← Real.rpow_mul hn_pos.le]
    have hcancel : (2 / 5) * β * (5 / (2 * β)) = 1 := by field_simp
    rw [hcancel, Real.rpow_one]
  have hn_gt1 : 1 < n_r := by
    rw [hn_eq_xpow]; exact Real.one_lt_rpow (by linarith) (by positivity)
  have hn_ge2 : 2 ≤ n_r := by
    have h1 : x ≤ n_r := by
      rw [hn_eq_xpow]
      have hs : (1 : ℝ) ≤ 5 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ (5 / (2 * β)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs
    linarith
  -- (1) Case 1: 1 + n^(-(1-a)) < 2 < 1 + (1/8) log x ≤ n^(a - a')
  have hcase1 : 1 + n_r ^ (-(1 - a)) ≤ n_r ^ (a - a') := by
    have hneg_lt1 : n_r ^ (-(1 - a)) ≤ 1 := by
      calc n_r ^ (-(1 - a)) ≤ n_r ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by dsimp [a]; linarith)
        _ = 1 := Real.rpow_zero _
    have hlogx_gt8 : (8 : ℝ) < Real.log x := by
      rw [← Real.exp_lt_exp, Real.exp_log hx_pos]
      have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h8]
      have h1 : Real.exp 1 ^ 8 < (3 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ (by linarith [exp_one_lt_30_div_11]) (Real.exp_pos 1).le (by norm_num)
      have h2 : (3 : ℝ) ^ 8 < 60000000 := by norm_num
      linarith
    have hprod_gt1 : 1 < (a - a') * Real.log n_r := by
      have hlogn : Real.log n_r = (5 / (2 * β)) * Real.log x := by
        rw [hn_eq_xpow, Real.log_rpow hx_pos]
      rw [hlogn]
      have hcancel : (a - a') * (5 / (2 * β)) = 1 / 8 := by dsimp [a, a']; field_simp; ring
      have : (a - a') * ((5 / (2 * β)) * Real.log x) = (1 / 8) * Real.log x := by
        rw [← mul_assoc, hcancel]
      linarith
    have hexp_ge : 1 + (a - a') * Real.log n_r ≤ n_r ^ (a - a') := by
      rw [Real.rpow_def_of_pos hn_pos]
      have h := Real.add_one_le_exp (Real.log n_r * (a - a'))
      linarith [mul_comm (Real.log n_r) (a - a')]
    linarith
  -- (2) Exact m_lb = n^(1 - 3β/5)
  have hmlb_eq : m_lb = n_r ^ (1 - (3 / 5) * β) := by
    dsimp [m_lb, p_0]
    rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]
    have h1 : -a * 2 = -((3 / 5) * β) := by dsimp [a]; ring
    rw [h1]
    conv_rhs => rw [show (1 - (3 / 5) * β : ℝ) = -((3 / 5) * β) + 1 by ring]
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  have hp0_pos : 0 < p_0 := Real.rpow_pos_of_pos hn_pos _
  have hmlb_ge_x : x ≤ m_lb := by
    rw [hmlb_eq]; dsimp [x]
    exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
  have hmlb_ge1400 : (1400 : ℝ) ≤ m_lb := by linarith
  have hmlb_sub1 : m_lb / 2 ≤ m_lb - 1 := by linarith
  -- (3) Spectral hypothesis: m_lb = n^(1-β) * x
  have hspec_ok : n_r ^ (1 - β) ≤ ε ^ 2 / (19200 * Real.log (40 / ε)) * (m_lb - 1) := by
    have hmul : n_r ^ (1 - β) * x = m_lb := by
      rw [hmlb_eq]; dsimp [x]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h2x : 2 / x < ε ^ 2 / (19200 * Real.log (40 / ε)) := by
      rw [div_lt_div_iff₀ hx_pos (by positivity)]
      have h1 : 18500000 * Real.log (40 / ε) < x * ε ^ 3 := (div_lt_iff₀ (pow_pos hε0 3)).mp hx_gt_fac
      have h2 : x * ε ^ 3 ≤ x * ε ^ 2 := by nlinarith
      nlinarith [hlog_pos]
    have h3 : n_r ^ (1 - β) < ε ^ 2 / (19200 * Real.log (40 / ε)) * (m_lb / 2) := by
      have h := mul_lt_mul_of_pos_right h2x (by positivity : 0 < m_lb / 2)
      have hlhs : 2 / x * (m_lb / 2) = n_r ^ (1 - β) := by rw [← hmul]; field_simp [hx_pos.ne']
      linarith
    have hfac : 0 ≤ ε ^ 2 / (19200 * Real.log (40 / ε)) := by positivity
    nlinarith
  -- (4) Rounding hypothesis
  have hround_ok : 185000 * Real.log (40 / ε) / ε ^ 3 * Real.log (2 * n_r + 1) ≤ m_lb - 1 := by
    have hcl := claim_x_div_log_3x (by linarith : 1 ≤ M) hx_ge
    have hlog3x_pos : 0 < Real.log (3 * x) := Real.log_pos (by linarith)
    have hlt_x : M * Real.log (3 * x) < x := (lt_div_iff₀ hlog3x_pos).mp hcl
    have hs_gt1 : (1 : ℝ) < 5 / (2 * β) := by rw [one_lt_div (by positivity)]; linarith
    have hlog2n1 := log_two_n_add_one_lt_mul_log_three_x (by linarith) hn_ge2 hs_gt1 hn_eq_xpow
    have hfac : 0 < 185000 * Real.log (40 / ε) / ε ^ 3 := by positivity
    have h1 : 185000 * Real.log (40 / ε) / ε ^ 3 * ((5 / (2 * β)) * Real.log (3 * x)) =
        (M * Real.log (3 * x)) / 2 := by
      dsimp [M, M2_g3_1]; field_simp [hβ0.ne', hε0.ne']; ring
    have h2 := mul_lt_mul_of_pos_left hlog2n1 hfac
    linarith
  -- (5) Branch 2 strictly beats n^(a'): (92 log(40/ε) / ε)^8 < x^3 ≤ (n^(2/5 - a'))^8
  have hbranch2_beat : n_r ^ a' < ε / (92 * Real.log (40 / ε)) * n_r ^ ((2 : ℝ) / 5) := by
    have hlog5 : Real.log (40 / ε) ^ 5 < 125000 / ε := by
      have h1 : (1 / 5 : ℝ) * Real.log (40 / ε) < (40 / ε) ^ ((1 : ℝ) / 5) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 40 / ε) (1 / 5))
        rw [Real.log_rpow (by positivity)] at h
        linarith
      have h2 : Real.log (40 / ε) < 5 * (40 / ε) ^ ((1 : ℝ) / 5) := by linarith
      have h5 := pow_lt_pow_left₀ h2 hlog_pos.le (by norm_num : 5 ≠ 0)
      rw [mul_pow, ← Real.rpow_natCast ((40 / ε) ^ ((1 : ℝ) / 5)) 5,
          ← Real.rpow_mul (by positivity)] at h5
      norm_num at h5
      have hmul : (3125 : ℝ) * (40 / ε) = 125000 / ε := by ring
      linarith
    have hpow8 : (92 * Real.log (40 / ε) / ε) ^ 8 < x ^ 3 := by
      have hx3 : (18500000 * Real.log (40 / ε) / ε ^ 3) ^ 3 < x ^ 3 :=
        pow_lt_pow_left₀ hx_gt_fac (by positivity) (by norm_num)
      have hcmp : (92 * Real.log (40 / ε) / ε) ^ 8 < (18500000 * Real.log (40 / ε) / ε ^ 3) ^ 3 := by
        have hnum : (92 : ℝ) ^ 8 * 125000 < (18500000 : ℝ) ^ 3 := by norm_num
        have hlhs : (92 * Real.log (40 / ε) / ε) ^ 8 =
            ((92 : ℝ) ^ 8 * (ε * Real.log (40 / ε) ^ 5)) * (Real.log (40 / ε) ^ 3 / ε ^ 9) := by
          field_simp [hε0.ne']
        have hrhs : (18500000 * Real.log (40 / ε) / ε ^ 3) ^ 3 =
            (18500000 : ℝ) ^ 3 * (Real.log (40 / ε) ^ 3 / ε ^ 9) := by
          field_simp [hε0.ne']
        have hlt_eps : ε * Real.log (40 / ε) ^ 5 < 125000 := by
          have := mul_lt_mul_of_pos_left hlog5 hε0
          rwa [mul_div_cancel₀ _ hε0.ne'] at this
        have hcoeff : (92 : ℝ) ^ 8 * (ε * Real.log (40 / ε) ^ 5) < (18500000 : ℝ) ^ 3 := by
          have : (92 : ℝ) ^ 8 * (ε * Real.log (40 / ε) ^ 5) < (92 : ℝ) ^ 8 * 125000 :=
            mul_lt_mul_of_pos_left hlt_eps (by positivity)
          linarith
        rw [hlhs, hrhs]
        exact mul_lt_mul_of_pos_right hcoeff (by positivity)
      linarith
    have hx3_le : x ^ 3 ≤ (n_r ^ ((2 : ℝ) / 5 - a')) ^ 8 := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_natCast (n_r ^ ((2 : ℝ) / 5 - a')) 8]
      dsimp [x]
      rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by dsimp [a']; norm_num; linarith)
    have hlt_base : 92 * Real.log (40 / ε) / ε < n_r ^ ((2 : ℝ) / 5 - a') :=
      lt_of_pow_lt_pow_left₀ 8 (Real.rpow_pos_of_pos hn_pos _).le (lt_of_lt_of_le hpow8 hx3_le)
    have h1 : 1 < ε / (92 * Real.log (40 / ε)) * n_r ^ ((2 : ℝ) / 5 - a') := by
      have hmul := mul_lt_mul_of_pos_left hlt_base (by positivity : 0 < ε / (92 * Real.log (40 / ε)))
      have hlhs : ε / (92 * Real.log (40 / ε)) * (92 * Real.log (40 / ε) / ε) = 1 := by
        field_simp [hε0.ne', hlog_pos.ne']
      linarith
    have hmul := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hn_pos a')
    have hrhs : ε / (92 * Real.log (40 / ε)) * n_r ^ ((2 : ℝ) / 5 - a') * n_r ^ a' =
        ε / (92 * Real.log (40 / ε)) * n_r ^ ((2 : ℝ) / 5) := by
      rw [mul_assoc, ← Real.rpow_add hn_pos]; ring_nf
    linarith
  have hbranch2_mono : ε / (92 * Real.log (40 / ε)) * n_r ^ ((2 : ℝ) / 5) ≤
      ε / (92 * Real.log (40 / ε)) * n_r ^ (1 - (3 / 5) * β) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)) (by positivity)
  exact ⟨hn_ge2, hcase1, hmlb_eq, hp0_pos, hmlb_ge1400, hspec_ok, hround_ok,
         hbranch2_beat, hbranch2_mono⟩

/-- **Theorem G3-1(b) (Sparse Dichotomy — `ε`-Independent Polynomial Exponent `β / 4`).** -/
theorem theorem_g3_1_sparse_dichotomy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_g3_1 ε β ≤ (n : ℝ)) :
    (∃ I : Finset (Fin n), IsIndepSet G I ∧ (n : ℝ) ^ ((1 / 4 : ℝ) * β) ≤ (I.card : ℝ)) ∨
    (∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      ε / (92 * Real.log (40 / ε)) * (n : ℝ) ^ (1 - (3 / 5) * β) < (R.card : ℝ) ∧
      ε / (92 * Real.log (40 / ε)) * (n : ℝ) ^ ((2 : ℝ) / 5) ≤
        ε / (92 * Real.log (40 / ε)) * (n : ℝ) ^ (1 - (3 / 5) * β) ∧
      (n : ℝ) ^ ((1 / 4 : ℝ) * β) < ε / (92 * Real.log (40 / ε)) * (n : ℝ) ^ ((2 : ℝ) / 5)) := by
  rcases n1_g3_1_bounds hε0 hε1 hβ0 hβ1 hn1 with
    ⟨hn2_r, hcase1, hmlb_eq, hp0_pos, hmlb1400, hspec_ok, hround_ok, hbeat, hmono⟩
  have hn2 : 2 ≤ n := by exact_mod_cast hn2_r
  by_cases hsparse : combDensity G Finset.univ < (n : ℝ) ^ (-((3 / 10 : ℝ) * β))
  · left
    exact turan_beats_target G hn2 hsparse hcase1
  · right
    push Not at hsparse
    rcases theorem_g3_1_dense_nonasymptotic G hn2 hε0 hε1 hp0_pos hspec hsparse
        hmlb1400 hspec_ok hround_ok with
      ⟨R, hR_reg, hR_pos, hR_card⟩
    have hR_card' : ε / (92 * Real.log (40 / ε)) * (n : ℝ) ^ (1 - (3 / 5) * β) < (R.card : ℝ) := by
      have : ε / (92 * Real.log (40 / ε)) * ((n : ℝ) ^ (-((3 / 10 : ℝ) * β))) ^ 2 * (n : ℝ) =
          ε / (92 * Real.log (40 / ε)) * (((n : ℝ) ^ (-((3 / 10 : ℝ) * β))) ^ 2 * (n : ℝ)) := by ring
      rw [this, hmlb_eq] at hR_card
      exact hR_card
    exact ⟨R, hR_reg, hR_pos, hR_card', hmono, hbeat⟩

/-- **Theorem G3-1(b) (Unconditional `ε`-Independent Sparse Bound `f(G, 1+ε) ≥ n^{(1/4) β}`).** -/
theorem theorem_g3_1_sparse_unconditional {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_g3_1 ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ ((1 / 4 : ℝ) * β) ≤ (R.card : ℝ) := by
  rcases theorem_g3_1_sparse_dichotomy G hε0 hε1 hβ0 hβ1 hspec hn1 with
    ⟨I, hI_ind, hI_card⟩ | ⟨R, hR_reg, _, hR_card, hmono, hbeat⟩
  · exact ⟨I, isNearlyRegular_of_isIndepSet G I (1 + ε) hI_ind, hI_card⟩
  · exact ⟨R, hR_reg, by linarith⟩

/-- **Theorem G3-1(b) Explicit Specialization at `β = 1/2`: `f(G, 1+ε) ≥ n^{1/8}`.** -/
theorem theorem_g3_1_beta_half {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ ((1 : ℝ) / 2)))
    (hn1 : n1_g3_1 ε (1 / 2) ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (R.card : ℝ) := by
  have hspec' : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    have : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rwa [this]
  rcases theorem_g3_1_sparse_unconditional G hε0 hε1 (by norm_num) (by norm_num) hspec' hn1 with
    ⟨R, hR_reg, hR_card⟩
  refine ⟨R, hR_reg, ?_⟩
  have heq : (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 := by norm_num
  rwa [heq] at hR_card

end TheoremG3_1

/-! ## Part B: Theorem G3-3 (Lean-4 Drop-In Upgrade, `E_0 < 23`, `lemma2_1_unconditional_closed_form` Only) -/

section TheoremG3_3

/-- Exact density-increment exponent for Theorem G3-3: `ln(4) / ln(17/16) ≈ 22.867 < 23`. -/
noncomputable def E0_g3_3 : ℝ :=
  Real.log (1 / (1 / 4 : ℝ)) / Real.log (1 + 1 / 16)

/-- Locked sparse constant `M_3(ε, β) = 110000 ln(16/ε) / (β ε^3)` for Theorem G3-3. -/
noncomputable def M3_g3_3 (ε β : ℝ) : ℝ :=
  110000 * Real.log (16 / ε) / (β * ε ^ 3)

/-- Locked sparse threshold `n_1^{(3)}(ε, β) = (2 M_3 ln(6 M_3))^(30 / (7 β))` for Theorem G3-3. -/
noncomputable def n1_g3_3 (ε β : ℝ) : ℝ :=
  (2 * M3_g3_3 ε β * Real.log (6 * M3_g3_3 ε β)) ^ (30 / (7 * β))

lemma E0_g3_3_lt_23 : E0_g3_3 < 23 := by
  unfold E0_g3_3
  have h1 : (1 / (1 / 4 : ℝ)) = 4 := by norm_num
  have h2 : (1 + 1 / 16 : ℝ) = 17 / 16 := by norm_num
  rw [h1, h2]
  have hlog_pos : 0 < Real.log (17 / 16 : ℝ) := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog_pos]
  have hpow : (4 : ℝ) < (17 / 16 : ℝ) ^ (23 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  exact hlog

lemma log_16_bounds : (5 / 2 : ℝ) < Real.log 16 ∧ Real.log 16 < 3 := by
  constructor
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have h2 : Real.exp (5 / 2 : ℝ) ^ 2 < (16 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h5 : (2 : ℕ) * (5 / 2 : ℝ) = 5 := by norm_num
      rw [h5]
      have he5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he5]
      have h1 : Real.exp 1 ^ 5 < (30 / 11 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
      have hnum : (30 / 11 : ℝ) ^ 5 < (16 : ℝ) ^ 2 := by norm_num
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hgt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have h1 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have h2 : (16 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
    linarith

/-- Exact Hoeffding tail bound for Theorem G3-3: `(m^2/8) exp(-m/8) ≤ 1/48` for `m ≥ 100`. -/
lemma g3_3_tail_bound {m_r : ℝ} (hm : 100 ≤ m_r) :
    ((1 / 4 : ℝ) / (1 / 2)) ^ 2 * (m_r ^ 2 / 2) *
      Real.exp (-2 * ((1 / 2 : ℝ) - 1 / 4) ^ 2 * m_r) ≤ 1 / 48 := by
  have hm_pos : 0 < m_r := by linarith
  have hlog : Real.log (m_r / 100) ≤ m_r / 100 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hm_pos.ne' (by norm_num)] at hlog
  -- 2 log m_r - m_r / 8 ≤ 2 log 100 - 12.5
  have hdiff : 2 * Real.log m_r - m_r / 8 ≤ 2 * Real.log 100 - 25 / 2 := by linarith
  have hexp_le := Real.exp_le_exp.mpr hdiff
  have hlhs_exp : Real.exp (2 * Real.log m_r - m_r / 8) = m_r ^ 2 * Real.exp (-m_r / 8) := by
    rw [sub_eq_add_neg, Real.exp_add]
    have h2m : Real.exp (2 * Real.log m_r) = m_r ^ 2 := by
      rw [show (2 : ℝ) * Real.log m_r = ((2 : ℕ) : ℝ) * Real.log m_r by norm_num,
          Real.exp_nat_mul, Real.exp_log hm_pos]
    rw [h2m, neg_div]
  have hrhs_exp : Real.exp (2 * Real.log 100 - 25 / 2) = 10000 / Real.exp (25 / 2) := by
    rw [Real.exp_sub]
    have h2c : Real.exp (2 * Real.log 100) = 10000 := by
      rw [show (2 : ℝ) * Real.log 100 = ((2 : ℕ) : ℝ) * Real.log 100 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    rw [h2c]
  have hexp_125 : (60000 : ℝ) < Real.exp (25 / 2) := by
    have hle : Real.exp 12 ≤ Real.exp (25 / 2) := Real.exp_le_exp.mpr (by norm_num)
    have hgt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h12 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    have h1 : (2.718 : ℝ) ^ 12 < Real.exp 1 ^ 12 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have h2 : (60000 : ℝ) < (2.718 : ℝ) ^ 12 := by norm_num
    linarith
  have h10k : 10000 / Real.exp (25 / 2) ≤ 1 / 6 := by
    rw [div_le_iff₀ (Real.exp_pos _)]; linarith
  have hcoeff : ((1 / 4 : ℝ) / (1 / 2)) ^ 2 * (m_r ^ 2 / 2) *
      Real.exp (-2 * ((1 / 2 : ℝ) - 1 / 4) ^ 2 * m_r) =
      (1 / 8) * (m_r ^ 2 * Real.exp (-m_r / 8)) := by
    have harg : -2 * ((1 / 2 : ℝ) - 1 / 4) ^ 2 * m_r = -m_r / 8 := by ring
    rw [harg]; ring
  rw [hcoeff]
  linarith

/-- Core extraction for Theorem G3-3 (`E_0 < 23`) using ONLY `lemma2_1_unconditional_closed_form`. -/
theorem g3_3_core_extract {m n : ℕ} (hmn : m ≤ n)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {ε Λ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G') Λ)
    (hm_ge : (100 : ℝ) ≤ (m : ℝ))
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hdisc : ∀ S : Finset (Fin m), (1 / 4 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + 1 / 16) * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)))
    (hΛ : Λ ≤ ε ^ 2 / (1280 * Real.log (16 / ε)) *
      (((m : ℝ) - 1) * combDensity G' Finset.univ))
    (hround : 12300 * Real.log (16 / ε) / ε ^ 3 * Real.log (2 * (n : ℝ) + 1) ≤
      ((m : ℝ) - 1) * combDensity G' Finset.univ) :
    ∃ R : Finset (Fin m),
      IsNearlyRegular G' R (1 + ε) ∧
      HasPosMinDeg G' R ∧
      ε / (37 * Real.log (16 / ε)) * (m : ℝ) < (R.card : ℝ) := by
  have hm_ge2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog16 := log_16_bounds
  have hlog_ge : Real.log 16 ≤ Real.log (16 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hlog_pos : 0 < Real.log (16 / ε) := by linarith
  set α : ℝ := ε / (32 * Real.log (16 / ε))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < 1 / 80 := by
    dsimp [α]; rw [div_lt_iff₀ (by positivity)]
    nlinarith [hlog16.1]
  set p' : ℝ := combDensity G' Finset.univ
  set ρ' : ℝ := quadDensity G' Finset.univ
  have hmρ'_eq : (m : ℝ) * ρ' = ((m : ℝ) - 1) * p' := by
    dsimp [ρ', p']
    have h := quadDensity_eq_combDensity G' Finset.univ (by simpa using hm_ge2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [h]; field_simp
  have hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, adjMat G' i j) / ((m : ℝ) ^ 2) := by
    dsimp [ρ', quadDensity]
    rw [Fintype.card_fin, doubleEdgeCount_cast_eq_sum_adjMat]
  have hρ'_pos : 0 < ρ' := by
    have : 0 < (m : ℝ) * ρ' := by rw [hmρ'_eq]; exact mul_pos (by linarith) hp'_pos
    nlinarith
  have hκ_le : Λ / ((m : ℝ) * ρ') ≤ 1 / 1000 := by
    rw [hmρ'_eq, div_le_iff₀ (mul_pos (by linarith) hp'_pos)]
    have hcoeff : ε ^ 2 / (1280 * Real.log (16 / ε)) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      have hεsq : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith [hlog16.1]
    exact le_trans hΛ (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by linarith) hp'_pos.le))
  -- Uniform Shifted B-W2 floor > 3/4 = 0.75 via lemma2_1_unconditional_closed_form ONLY!
  have hfloor : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ 1 / 8 + α →
      HasFractionalCap (adjMat G') (1 / 2) ((1 + 1 / 16 + 1 / 48) * ρ') →
      (3 / 4 : ℝ) * ρ' < shiftedDensity (adjMat G') Λ S := by
    intro S hη_le hcapS
    set η : ℝ := 1 - (S.card : ℝ) / (m : ℝ)
    have hη_le11 : η ≤ 11 / 80 := by dsimp [η]; linarith
    have hS_pos : 0 < S.card := by
      have h1 : (69 / 80 : ℝ) ≤ (S.card : ℝ) / (m : ℝ) := by dsimp [η] at hη_le11; linarith
      have h2 : (0 : ℝ) < (S.card : ℝ) := by have := (le_div_iff₀ hm_r).mp h1; linarith
      exact_mod_cast h2
    have hη0 : 0 ≤ η := by
      have hle : (S.card : ℝ) ≤ (m : ℝ) := by
        have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
      have : (S.card : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_r).mpr hle
      dsimp [η]; linarith
    have hcap' : HasFractionalCap (adjMat G') (1 / 2) ((1 + (1 / 12 : ℝ)) * ρ') := by
      convert hcapS using 2; norm_num
    have hbw2 := lemma2_1_unconditional_closed_form hm_pos (adjMat G') (adjMat_symm G')
      (adjMat_nonneg G') Λ (1 / 2) (1 / 12) hspec.1 (by norm_num) (by norm_num)
      ρ' hρ'_def hρ'_pos hcap' S hS_pos (by dsimp [η] at hη_le11; linarith)
    dsimp only at hbw2
    have hκ0 : 0 ≤ Λ / ((m : ℝ) * ρ') := div_nonneg hspec.1 (mul_pos hm_r hρ'_pos).le
    have hmono := lemma2_1_closed_form_anti (ε_tilde := 1 / 12) (κ := Λ / ((m : ℝ) * ρ'))
      (by norm_num) hκ0 hη0 hη_le11 (by norm_num)
    have hκ_term : Λ / ((m : ℝ) * ρ') / (1 - (11 / 80 : ℝ)) ≤ (1 / 1000) / (69 / 80) := by
      rw [show (1 - (11 / 80 : ℝ)) = 69 / 80 by norm_num]
      exact div_le_div_of_nonneg_right hκ_le (by norm_num)
    have hnum : (3 / 4 : ℝ) <
        1 - 2 * ((11 / 80 : ℝ) / (1 - 11 / 80)) ^ 2 -
        (1 / 12 : ℝ) * ((1 + 11 / 80) / (1 - 11 / 80)) ^ 2 - (1 / 1000) / (69 / 80) := by norm_num
    have hgt : (3 / 4 : ℝ) < shiftedDensity (adjMat G') Λ S / ρ' := by linarith
    exact (lt_div_iff₀ hρ'_pos).mp hgt
  -- Boosted Case A decay contradiction: C_init * exp(-2 ln(16/ε)) < 0.036 < 0.75
  have hcontra : (1 + ((1 / 2 : ℝ) * (1 - α) / (α * (1 - 1 / 2))) * (1 / 16 + 1 / 48)) *
      Real.exp (-(ε / 2) * (1 / 8) / α) ≤ 3 / 4 := by
    have hexp_eq : Real.exp (-(ε / 2) * (1 / 8) / α) = (ε / 16) ^ 2 := by
      have harg : -(ε / 2) * (1 / 8) / α = -((2 : ℕ) : ℝ) * Real.log (16 / ε) := by
        dsimp [α]; field_simp [hε0.ne', hlog_pos.ne']; ring
      rw [harg, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity),
          inv_eq_one_div, div_pow, one_div_div, div_pow]
    rw [hexp_eq]
    have hC_le : 1 + ((1 / 2 : ℝ) * (1 - α) / (α * (1 - 1 / 2))) * (1 / 16 + 1 / 48) ≤
        1 + (8 / 3) * Real.log (16 / ε) / ε := by
      have h1 : (1 / 2 : ℝ) * (1 - α) / (α * (1 - 1 / 2)) * (1 / 16 + 1 / 48) =
          (1 / 12 : ℝ) * (1 - α) / α := by field_simp [hα_pos.ne']; ring
      have h2 : (1 / 12 : ℝ) * (1 - α) / α ≤ (1 / 12 : ℝ) / α :=
        div_le_div_of_nonneg_right (by linarith) hα_pos.le
      have h3 : (1 / 12 : ℝ) / α = (8 / 3) * Real.log (16 / ε) / ε := by
        dsimp [α]; field_simp [hε0.ne', hlog_pos.ne']; ring
      linarith
    have hmul_log : ε * Real.log (16 / ε) ≤ Real.log 16 :=
      mul_log_div_le_log (by linarith [exp_one_lt_30_div_11]) hε0 hε1
    have h1 : (1 + (8 / 3) * Real.log (16 / ε) / ε) * (ε / 16) ^ 2 =
        (ε ^ 2 + (8 / 3) * (ε * Real.log (16 / ε))) / 256 := by
      field_simp [hε0.ne']; ring
    have hprod := mul_le_mul_of_nonneg_right hC_le (sq_nonneg (ε / 16))
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    linarith [hlog16.2]
  have hΛ' : Λ ≤ (1 / 20) * ε * (1 / 2) * α * (((m : ℝ) - 1) * combDensity G' Finset.univ) := by
    have heq : (1 / 20 : ℝ) * ε * (1 / 2) * α = ε ^ 2 / (1280 * Real.log (16 / ε)) := by
      dsimp [α]; ring
    rw [heq]; exact hΛ
  have hround' : Real.log (2 * (n : ℝ) + 1) ≤
      (ε ^ 2 / 192) * (1 / 2) * α * (((m : ℝ) - 1) * combDensity G' Finset.univ) := by
    have h1 : (ε ^ 2 / 192) * (1 / 2) * α = ε ^ 3 / (12288 * Real.log (16 / ε)) := by
      dsimp [α]; ring
    rw [h1]
    have hmul := mul_le_mul_of_nonneg_left hround
      (by positivity : 0 ≤ ε ^ 3 / (12300 * Real.log (16 / ε)))
    have hlhs : ε ^ 3 / (12300 * Real.log (16 / ε)) *
        (12300 * Real.log (16 / ε) / ε ^ 3 * Real.log (2 * (n : ℝ) + 1)) =
        Real.log (2 * (n : ℝ) + 1) := by field_simp [hε0.ne', hlog_pos.ne']
    have hcoeff : ε ^ 3 / (12300 * Real.log (16 / ε)) ≤ ε ^ 3 / (12288 * Real.log (16 / ε)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by linarith) hp'_pos.le))
  rcases core_extract_decoupled hm_ge2 hmn G' hε0 hε1 hspec hp'_pos
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 16) hdisc (g3_3_tail_bound hm_ge) hα_pos (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 8) (by linarith) (by norm_num) (by norm_num)
      (by rw [le_div_iff₀ (by linarith)]; linarith) hfloor hcontra hΛ' hround' with
    ⟨R, hR_reg, hR_pos, hR_card⟩
  refine ⟨R, hR_reg, hR_pos, ?_⟩
  have h1 : ε / (37 * Real.log (16 / ε)) * (m : ℝ) ≤ (1 - ε / 8) * α * (m : ℝ) := by
    have h78 : (7 / 8 : ℝ) ≤ 1 - ε / 8 := by linarith
    have hcoeff : ε / (37 * Real.log (16 / ε)) ≤ (7 / 8 : ℝ) * α := by
      dsimp [α]
      rw [show (7 / 8 : ℝ) * (ε / (32 * Real.log (16 / ε))) =
          7 * ε / (256 * Real.log (16 / ε)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < ε * Real.log (16 / ε) := mul_pos hε0 hlog_pos
      linarith only [hpos]
    have h2 : (7 / 8 : ℝ) * α ≤ (1 - ε / 8) * α := mul_le_mul_of_nonneg_right h78 hα_pos.le
    exact mul_le_mul_of_nonneg_right (le_trans hcoeff h2) hm_r.le
  linarith

/-- **Theorem G3-3 (Dense Non-Asymptotic, `E_0 < 23`, `lemma2_1_unconditional_closed_form` Only).**
Unconditional on `SimpleGraph (Fin n)`: yields `|R| > (ε / (37 ln(16/ε))) p^{23} n`. -/
theorem theorem_g3_3_dense_nonasymptotic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {ε p Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p)
    (hspec : CenteredSpectralCap (adjMat G) Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm_ge : (100 : ℝ) ≤ p ^ 23 * (n : ℝ))
    (hΛ : Λ ≤ ε ^ 2 / (1280 * Real.log (16 / ε)) * (p ^ 23 * (n : ℝ) - 1))
    (hround : 12300 * Real.log (16 / ε) / ε ^ 3 * Real.log (2 * (n : ℝ) + 1) ≤
      p ^ 23 * (n : ℝ) - 1) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      ε / (37 * Real.log (16 / ε)) * p ^ 23 * (n : ℝ) < (R.card : ℝ) := by
  have hp1 : p ≤ 1 := le_trans hdG (combDensity_le_one G Finset.univ (by simpa using hn))
  have hpow_le : p ^ (23 : ℕ) ≤ p ^ E0_g3_3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by exact_mod_cast E0_g3_3_lt_23.le)
  have hmlb_ge : p ^ 23 * (n : ℝ) ≤ p ^ E0_g3_3 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
  have hmlb_2g : 2 / (1 / 4 : ℝ) ≤
      p ^ (Real.log (1 / (1 / 4 : ℝ)) / Real.log (1 + 1 / 16)) * (n : ℝ) := by
    change 2 / (1 / 4 : ℝ) ≤ p ^ E0_g3_3 * (n : ℝ); linarith
  rcases lemma3_1_density_increment G hn hp0 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num) hdG hmlb_2g with
    ⟨k, ch, _, _, _, _, hinv, hdiscU⟩
  let U : Finset (Fin n) := ch ⟨k, Nat.lt_succ_self k⟩
  have hU_inv := hinv ⟨k, Nat.lt_succ_self k⟩
  have hm_ge_mlb : p ^ 23 * (n : ℝ) ≤ (U.card : ℝ) := le_trans hmlb_ge hU_inv.2.2.1
  have hpU_pos : 0 < combDensity G U := lt_of_lt_of_le (by positivity) hU_inv.2.2.2.1
  have hmlb_ge' : p ^ 23 * (n : ℝ) ≤
      p ^ (Real.log (1 / (1 / 4 : ℝ)) / Real.log (1 + 1 / 16)) * (n : ℝ) := hmlb_ge
  have hprod_m1 : p ^ 23 * (n : ℝ) - 1 ≤ ((U.card : ℝ) - 1) * combDensity G U :=
    le_trans (by linarith only [hmlb_ge']) hU_inv.2.2.2.2.2
  have hU_le_n : U.card ≤ n := by
    have := Finset.card_le_univ U; rwa [Fintype.card_fin] at this
  let G' := inducedFinGraph G U
  have hspec' : CenteredSpectralCap (adjMat G') Λ := lemma1_1_graph_interlacing G Λ hspec U
  have hp'_eq : combDensity G' Finset.univ = combDensity G U := combDensity_inducedFinGraph G U
  have hdisc' := discrete_cap_inducedFinGraph G U hdiscU
  have hlog_pos : 0 < Real.log (16 / ε) := by
    have h := log_16_bounds.1
    have hle : Real.log 16 ≤ Real.log (16 / ε) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have hΛ' : Λ ≤ ε ^ 2 / (1280 * Real.log (16 / ε)) *
      (((U.card : ℝ) - 1) * combDensity G' Finset.univ) := by
    rw [hp'_eq]; exact le_trans hΛ (mul_le_mul_of_nonneg_left hprod_m1 (by positivity))
  have hround' : 12300 * Real.log (16 / ε) / ε ^ 3 * Real.log (2 * (n : ℝ) + 1) ≤
      ((U.card : ℝ) - 1) * combDensity G' Finset.univ := by
    rw [hp'_eq]; exact le_trans hround hprod_m1
  rcases g3_3_core_extract hU_le_n G' hε0 hε1 hspec' (le_trans hm_ge hm_ge_mlb)
      (by rwa [hp'_eq]) hdisc' hΛ' hround' with
    ⟨R', hR'_reg, hR'_pos, hR'_card⟩
  refine ⟨liftSubset U R', isNearlyRegular_liftSubset G U R' (1 + ε) hR'_reg,
    hasPosMinDeg_liftSubset G U R' hR'_pos, ?_⟩
  rw [liftSubset_card]
  have h1 : ε / (37 * Real.log (16 / ε)) * p ^ 23 * (n : ℝ) ≤
      ε / (37 * Real.log (16 / ε)) * (U.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_ge_mlb (by positivity : 0 ≤ ε / (37 * Real.log (16 / ε)))
    linarith
  linarith

/-- Analytic helper for Theorem G3-3 sparse dichotomy at `n ≥ n1_g3_3 ε β`. -/
lemma n1_g3_3_bounds {ε β n_r : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hn : n1_g3_3 ε β ≤ n_r) :
    let a : ℝ := (1 / 30) * β
    let a' : ℝ := (1 / 35) * β
    let p_0 : ℝ := n_r ^ (-a)
    let m_lb : ℝ := p_0 ^ 23 * n_r
    (2 ≤ n_r) ∧
    (1 + n_r ^ (-(1 - a)) ≤ n_r ^ (a - a')) ∧
    (m_lb = n_r ^ (1 - (23 / 30) * β)) ∧
    (0 < p_0) ∧
    ((100 : ℝ) ≤ m_lb) ∧
    (n_r ^ (1 - β) ≤ ε ^ 2 / (1280 * Real.log (16 / ε)) * (m_lb - 1)) ∧
    (12300 * Real.log (16 / ε) / ε ^ 3 * Real.log (2 * n_r + 1) ≤ m_lb - 1) ∧
    (n_r ^ a' < ε / (37 * Real.log (16 / ε)) * n_r ^ ((7 : ℝ) / 30)) ∧
    (ε / (37 * Real.log (16 / ε)) * n_r ^ ((7 : ℝ) / 30) ≤
      ε / (37 * Real.log (16 / ε)) * n_r ^ (1 - (23 / 30) * β)) := by
  intro a a' p_0 m_lb
  have hlog16 := log_16_bounds
  have hlog_ge : Real.log 16 ≤ Real.log (16 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hlog_pos : 0 < Real.log (16 / ε) := by linarith
  set M : ℝ := M3_g3_3 ε β
  have hβe3_le1 : β * ε ^ 3 ≤ 1 :=
    mul_le_one₀ hβ1 (pow_nonneg hε0.le 3) (pow_le_one₀ hε0.le hε1)
  have hM_ge : 275000 ≤ M := by
    dsimp [M, M3_g3_3]; rw [le_div_iff₀ (by positivity)]; nlinarith [hlog16.1]
  have hlog6M_gt10 : (10 : ℝ) < Real.log (6 * M) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
    have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    have h1 : Real.exp 1 ^ 10 < (30 / 11 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
    have h2 : (30 / 11 : ℝ) ^ 10 < 6 * 275000 := by norm_num
    linarith
  have h2M_pos : 0 < 2 * M * Real.log (6 * M) := by positivity
  have hn_pos : 0 < n_r := by
    unfold n1_g3_3 at hn
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos h2M_pos _) hn
  set x : ℝ := n_r ^ ((7 / 30) * β)
  have hx_ge : 2 * M * Real.log (6 * M) ≤ x := by
    unfold n1_g3_3 at hn
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos h2M_pos _).le hn (by positivity : 0 ≤ (7 / 30) * β)
    rw [← Real.rpow_mul h2M_pos.le] at h1
    have hcancel : (30 / (7 * β)) * ((7 / 30) * β) = 1 := by field_simp
    rw [hcancel, Real.rpow_one] at h1
    exact h1
  have hx_gt_20M : 20 * M < x := by nlinarith
  have hx_gt_fac : 2200000 * Real.log (16 / ε) / ε ^ 3 < x := by
    have h1 : 20 * (110000 * Real.log (16 / ε) / ε ^ 3) ≤ 20 * M := by
      dsimp [M, M3_g3_3]
      have hdiv : 110000 * Real.log (16 / ε) / ε ^ 3 ≤
          110000 * Real.log (16 / ε) / (β * ε ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hlog_pos (pow_pos hε0 3)]
      linarith
    have h2 : 20 * (110000 * Real.log (16 / ε) / ε ^ 3) = 2200000 * Real.log (16 / ε) / ε ^ 3 := by
      ring
    linarith
  have hx_gt_5M : 5000000 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hn_eq_xpow : n_r = x ^ (30 / (7 * β)) := by
    dsimp [x]; rw [← Real.rpow_mul hn_pos.le]
    have hcancel : (7 / 30) * β * (30 / (7 * β)) = 1 := by field_simp
    rw [hcancel, Real.rpow_one]
  have hn_gt1 : 1 < n_r := by
    rw [hn_eq_xpow]; exact Real.one_lt_rpow (by linarith) (by positivity)
  have hn_ge2 : 2 ≤ n_r := by
    have h1 : x ≤ n_r := by
      rw [hn_eq_xpow]
      have hs : (1 : ℝ) ≤ 30 / (7 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ (30 / (7 * β)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs
    linarith
  -- (1) Case 1: n^(1 - a) * ((a - a') log n) > x * (1/49 * 10) > 1
  have hcase1 : 1 + n_r ^ (-(1 - a)) ≤ n_r ^ (a - a') := by
    have hn1a_ge_x : x ≤ n_r ^ (1 - a) := by
      dsimp [x, a]
      exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
    have hlogx_gt10 : (10 : ℝ) < Real.log x := by
      rw [← Real.exp_lt_exp, Real.exp_log hx_pos]
      have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h10]
      have h1 : Real.exp 1 ^ 10 < (30 / 11 : ℝ) ^ 10 :=
        pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
      have h2 : (30 / 11 : ℝ) ^ 10 < 5000000 := by norm_num
      linarith
    have hprod_gt : (10 / 49 : ℝ) < (a - a') * Real.log n_r := by
      have hlogn : Real.log n_r = (30 / (7 * β)) * Real.log x := by
        rw [hn_eq_xpow, Real.log_rpow hx_pos]
      rw [hlogn]
      have hcancel : (a - a') * (30 / (7 * β)) = 1 / 49 := by dsimp [a, a']; field_simp; ring
      have : (a - a') * ((30 / (7 * β)) * Real.log x) = (1 / 49) * Real.log x := by
        rw [← mul_assoc, hcancel]
      linarith
    have hprod1 : 1 < n_r ^ (1 - a) * ((a - a') * Real.log n_r) := by nlinarith
    have hneg_lt : n_r ^ (-(1 - a)) < (a - a') * Real.log n_r := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div, div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      linarith
    have hexp_ge : 1 + (a - a') * Real.log n_r ≤ n_r ^ (a - a') := by
      rw [Real.rpow_def_of_pos hn_pos]
      have h := Real.add_one_le_exp (Real.log n_r * (a - a'))
      linarith [mul_comm (Real.log n_r) (a - a')]
    linarith
  -- (2) Exact m_lb = n^(1 - 23β/30)
  have hmlb_eq : m_lb = n_r ^ (1 - (23 / 30) * β) := by
    dsimp [m_lb, p_0]
    rw [← Real.rpow_natCast _ 23, ← Real.rpow_mul hn_pos.le]
    have h1 : -a * (23 : ℕ) = -((23 / 30) * β) := by dsimp [a]; norm_num; ring
    rw [h1]
    conv_rhs => rw [show (1 - (23 / 30) * β : ℝ) = -((23 / 30) * β) + 1 by ring]
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  have hp0_pos : 0 < p_0 := Real.rpow_pos_of_pos hn_pos _
  have hmlb_ge_x : x ≤ m_lb := by
    rw [hmlb_eq]; dsimp [x]
    exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
  have hmlb_ge100 : (100 : ℝ) ≤ m_lb := by linarith
  have hmlb_sub1 : m_lb / 2 ≤ m_lb - 1 := by linarith
  -- (3) Spectral hypothesis
  have hspec_ok : n_r ^ (1 - β) ≤ ε ^ 2 / (1280 * Real.log (16 / ε)) * (m_lb - 1) := by
    have hmul : n_r ^ (1 - β) * x = m_lb := by
      rw [hmlb_eq]; dsimp [x]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h2x : 2 / x < ε ^ 2 / (1280 * Real.log (16 / ε)) := by
      rw [div_lt_div_iff₀ hx_pos (by positivity)]
      have h1 : 2200000 * Real.log (16 / ε) < x * ε ^ 3 := (div_lt_iff₀ (pow_pos hε0 3)).mp hx_gt_fac
      have h2 : x * ε ^ 3 ≤ x * ε ^ 2 := by nlinarith
      nlinarith [hlog_pos]
    have h3 : n_r ^ (1 - β) < ε ^ 2 / (1280 * Real.log (16 / ε)) * (m_lb / 2) := by
      have h := mul_lt_mul_of_pos_right h2x (by positivity : 0 < m_lb / 2)
      have hlhs : 2 / x * (m_lb / 2) = n_r ^ (1 - β) := by rw [← hmul]; field_simp [hx_pos.ne']
      linarith
    have hfac : 0 ≤ ε ^ 2 / (1280 * Real.log (16 / ε)) := by positivity
    nlinarith
  -- (4) Rounding hypothesis
  have hround_ok : 12300 * Real.log (16 / ε) / ε ^ 3 * Real.log (2 * n_r + 1) ≤ m_lb - 1 := by
    have hcl := claim_x_div_log_3x (by linarith : 1 ≤ M) hx_ge
    have hlog3x_pos : 0 < Real.log (3 * x) := Real.log_pos (by linarith)
    have hlt_x : M * Real.log (3 * x) < x := (lt_div_iff₀ hlog3x_pos).mp hcl
    have hs_gt1 : (1 : ℝ) < 30 / (7 * β) := by rw [one_lt_div (by positivity)]; linarith
    have hlog2n1 := log_two_n_add_one_lt_mul_log_three_x (by linarith) hn_ge2 hs_gt1 hn_eq_xpow
    have hfac : 0 < 12300 * Real.log (16 / ε) / ε ^ 3 := by positivity
    have h1 : 12300 * Real.log (16 / ε) / ε ^ 3 * ((30 / (7 * β)) * Real.log (3 * x)) ≤
        (M * Real.log (3 * x)) / 2 := by
      have hcoeff : (12300 : ℝ) * (30 / 7) ≤ 110000 / 2 := by norm_num
      have hpos : 0 < Real.log (16 / ε) / (β * ε ^ 3) * Real.log (3 * x) := by positivity
      have hlhs : 12300 * Real.log (16 / ε) / ε ^ 3 * ((30 / (7 * β)) * Real.log (3 * x)) =
          ((12300 : ℝ) * (30 / 7)) * (Real.log (16 / ε) / (β * ε ^ 3) * Real.log (3 * x)) := by
        field_simp [hβ0.ne', hε0.ne']
      have hrhs : (M * Real.log (3 * x)) / 2 =
          (110000 / 2 : ℝ) * (Real.log (16 / ε) / (β * ε ^ 3) * Real.log (3 * x)) := by
        dsimp [M, M3_g3_3]; field_simp [hβ0.ne', hε0.ne']
      rw [hlhs, hrhs]; exact mul_le_mul_of_nonneg_right hcoeff hpos.le
    have h2 := mul_lt_mul_of_pos_left hlog2n1 hfac
    linarith
  -- (5) Branch 2 strictly beats n^(a'): (37 log(16/ε) / ε)^2 < x ≤ (n^(7/30 - a'))^2
  have hbranch2_beat : n_r ^ a' < ε / (37 * Real.log (16 / ε)) * n_r ^ ((7 : ℝ) / 30) := by
    have hmul_log : ε * Real.log (16 / ε) ≤ Real.log 16 :=
      mul_log_div_le_log (by linarith [exp_one_lt_30_div_11]) hε0 hε1
    have hsq_lt_x : (37 * Real.log (16 / ε) / ε) ^ 2 < x := by
      have h1 : (37 * Real.log (16 / ε) / ε) ^ 2 < 2200000 * Real.log (16 / ε) / ε ^ 3 := by
        have hlhs : (37 * Real.log (16 / ε) / ε) ^ 2 =
            (1369 * (ε * Real.log (16 / ε))) * (Real.log (16 / ε) / ε ^ 3) := by
          field_simp [hε0.ne']; ring
        have hrhs : 2200000 * Real.log (16 / ε) / ε ^ 3 =
            2200000 * (Real.log (16 / ε) / ε ^ 3) := by ring
        rw [hlhs, hrhs]
        exact mul_lt_mul_of_pos_right (by linarith [hlog16.2]) (by positivity)
      linarith
    have hx_le : x ≤ (n_r ^ ((7 : ℝ) / 30 - a')) ^ 2 := by
      rw [← Real.rpow_two (n_r ^ ((7 : ℝ) / 30 - a')), ← Real.rpow_mul hn_pos.le]
      dsimp [x, a']
      exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
    have hlt_base : 37 * Real.log (16 / ε) / ε < n_r ^ ((7 : ℝ) / 30 - a') :=
      lt_of_pow_lt_pow_left₀ 2 (Real.rpow_pos_of_pos hn_pos _).le (lt_of_lt_of_le hsq_lt_x hx_le)
    have h1 : 1 < ε / (37 * Real.log (16 / ε)) * n_r ^ ((7 : ℝ) / 30 - a') := by
      have hmul := mul_lt_mul_of_pos_left hlt_base (by positivity : 0 < ε / (37 * Real.log (16 / ε)))
      have hlhs : ε / (37 * Real.log (16 / ε)) * (37 * Real.log (16 / ε) / ε) = 1 := by
        field_simp [hε0.ne', hlog_pos.ne']
      linarith
    have hmul := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hn_pos a')
    have hrhs : ε / (37 * Real.log (16 / ε)) * n_r ^ ((7 : ℝ) / 30 - a') * n_r ^ a' =
        ε / (37 * Real.log (16 / ε)) * n_r ^ ((7 : ℝ) / 30) := by
      rw [mul_assoc, ← Real.rpow_add hn_pos]; ring_nf
    linarith
  have hbranch2_mono : ε / (37 * Real.log (16 / ε)) * n_r ^ ((7 : ℝ) / 30) ≤
      ε / (37 * Real.log (16 / ε)) * n_r ^ (1 - (23 / 30) * β) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)) (by positivity)
  exact ⟨hn_ge2, hcase1, hmlb_eq, hp0_pos, hmlb_ge100, hspec_ok, hround_ok,
         hbranch2_beat, hbranch2_mono⟩

/-- **Theorem G3-3 (Sparse Dichotomy — `ε`-Independent Polynomial Exponent `β / 35`).** -/
theorem theorem_g3_3_sparse_dichotomy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_g3_3 ε β ≤ (n : ℝ)) :
    (∃ I : Finset (Fin n), IsIndepSet G I ∧ (n : ℝ) ^ ((1 / 35 : ℝ) * β) ≤ (I.card : ℝ)) ∨
    (∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      ε / (37 * Real.log (16 / ε)) * (n : ℝ) ^ (1 - (23 / 30) * β) < (R.card : ℝ) ∧
      ε / (37 * Real.log (16 / ε)) * (n : ℝ) ^ ((7 : ℝ) / 30) ≤
        ε / (37 * Real.log (16 / ε)) * (n : ℝ) ^ (1 - (23 / 30) * β) ∧
      (n : ℝ) ^ ((1 / 35 : ℝ) * β) < ε / (37 * Real.log (16 / ε)) * (n : ℝ) ^ ((7 : ℝ) / 30)) := by
  rcases n1_g3_3_bounds hε0 hε1 hβ0 hβ1 hn1 with
    ⟨hn2_r, hcase1, hmlb_eq, hp0_pos, hmlb100, hspec_ok, hround_ok, hbeat, hmono⟩
  have hn2 : 2 ≤ n := by exact_mod_cast hn2_r
  by_cases hsparse : combDensity G Finset.univ < (n : ℝ) ^ (-((1 / 30 : ℝ) * β))
  · left
    exact turan_beats_target G hn2 hsparse hcase1
  · right
    push Not at hsparse
    rcases theorem_g3_3_dense_nonasymptotic G hn2 hε0 hε1 hp0_pos hspec hsparse
        hmlb100 hspec_ok hround_ok with
      ⟨R, hR_reg, hR_pos, hR_card⟩
    have hR_card' : ε / (37 * Real.log (16 / ε)) * (n : ℝ) ^ (1 - (23 / 30) * β) < (R.card : ℝ) := by
      have : ε / (37 * Real.log (16 / ε)) * ((n : ℝ) ^ (-((1 / 30 : ℝ) * β))) ^ 23 * (n : ℝ) =
          ε / (37 * Real.log (16 / ε)) * (((n : ℝ) ^ (-((1 / 30 : ℝ) * β))) ^ 23 * (n : ℝ)) := by ring
      rw [this, hmlb_eq] at hR_card
      exact hR_card
    exact ⟨R, hR_reg, hR_pos, hR_card', hmono, hbeat⟩

/-- **Theorem G3-3 (Unconditional `ε`-Independent Sparse Bound `f(G, 1+ε) ≥ n^{β / 35}`).** -/
theorem theorem_g3_3_sparse_unconditional {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_g3_3 ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ ((1 / 35 : ℝ) * β) ≤ (R.card : ℝ) := by
  rcases theorem_g3_3_sparse_dichotomy G hε0 hε1 hβ0 hβ1 hspec hn1 with
    ⟨I, hI_ind, hI_card⟩ | ⟨R, hR_reg, _, hR_card, hmono, hbeat⟩
  · exact ⟨I, isNearlyRegular_of_isIndepSet G I (1 + ε) hI_ind, hI_card⟩
  · exact ⟨R, hR_reg, by linarith⟩

end TheoremG3_3

/-! ## Part C: Theorem G3-2 (Arbitrarily Sharp `E_0 = 1 + δ` & Optimal Sparse `n^{min(β, 1/2) - δ'}`) -/

section TheoremG3_2

/-- Scale parameter `γ_0(δ) = 4^{-(1 + δ) / δ}` for Theorem G3-2 (`δ ∈ (0, 1]`). -/
noncomputable def γ0_g3_2 (δ : ℝ) : ℝ :=
  (4 : ℝ) ^ (-(1 + δ) / δ)

/-- Increment parameter `ε_0(δ) = 4^{1 / δ} - 1` for Theorem G3-2 (`δ ∈ (0, 1]`). -/
noncomputable def ε0_g3_2 (δ : ℝ) : ℝ :=
  (4 : ℝ) ^ (1 / δ) - 1

/-- Explicit Bernoulli lifting floor `m_0(δ) = (8 / γ_0^2) ln(24 / γ_0)` for Theorem G3-2. -/
noncomputable def m0_g3_2 (δ : ℝ) : ℝ :=
  8 / (γ0_g3_2 δ) ^ 2 * Real.log (24 / γ0_g3_2 δ)

/-- Locked sparse constant for Theorem G3-2. -/
noncomputable def M2_g3_2 (ε d : ℝ) : ℝ :=
  200000 * Real.log (512 / (3 * ε * γ0_g3_2 (d / 2))) /
    (d * ε ^ 3 * (γ0_g3_2 (d / 2)) ^ 2)

/-- Locked sparse threshold `n_1^{(2)}(ε, δ')` for Theorem G3-2 (valid for ALL `δ' > 0`, `β ∈ (0, 1]`). -/
noncomputable def n1_g3_2 (ε δ' : ℝ) : ℝ :=
  let d : ℝ := min δ' (1 / 2)
  (2 * M2_g3_2 ε d * Real.log (6 * M2_g3_2 ε d)) ^ (4 / d)

lemma γ0_g3_2_pos (δ : ℝ) : 0 < γ0_g3_2 δ :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma γ0_g3_2_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : γ0_g3_2 δ ≤ 1 / 16 := by
  unfold γ0_g3_2
  have hexp : -(1 + δ) / δ ≤ (-2 : ℝ) := by
    rw [div_le_iff₀ hδ0]; linarith
  calc (4 : ℝ) ^ (-(1 + δ) / δ) ≤ (4 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = 1 / 16 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
        norm_num

lemma g3_2_prod_eq_quarter {δ : ℝ} (hδ0 : 0 < δ) :
    (1 + ε0_g3_2 δ) * γ0_g3_2 δ = 1 / 4 := by
  unfold ε0_g3_2 γ0_g3_2
  have h1 : 1 + ((4 : ℝ) ^ (1 / δ) - 1) = (4 : ℝ) ^ (1 / δ) := by ring
  rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
  have hexp : 1 / δ + -(1 + δ) / δ = (-1 : ℝ) := by field_simp [hδ0.ne']; ring
  rw [hexp, Real.rpow_neg_one]
  norm_num

lemma ε0_g3_2_ge_three {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 3 ≤ ε0_g3_2 δ := by
  unfold ε0_g3_2
  have h1 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hpow : (4 : ℝ) ^ (1 : ℝ) ≤ (4 : ℝ) ^ (1 / δ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_one] at hpow
  linarith

lemma g3_2_exponent_eq {δ : ℝ} (hδ0 : 0 < δ) :
    Real.log (1 / γ0_g3_2 δ) / Real.log (1 + ε0_g3_2 δ) = 1 + δ := by
  unfold γ0_g3_2 ε0_g3_2
  have hinv : 1 / (4 : ℝ) ^ (-(1 + δ) / δ) = (4 : ℝ) ^ ((1 + δ) / δ) := by
    rw [one_div, ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  have h1e : 1 + ((4 : ℝ) ^ (1 / δ) - 1) = (4 : ℝ) ^ (1 / δ) := by ring
  rw [hinv, h1e, Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  field_simp [hδ0.ne', hlog4.ne']

lemma m0_g3_2_gt_two_div_γ0 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    2 / γ0_g3_2 δ < m0_g3_2 δ := by
  have hγ_pos := γ0_g3_2_pos δ
  have hγ_le := γ0_g3_2_le hδ0 hδ1
  unfold m0_g3_2
  have hlog_gt1 : 1 < Real.log (24 / γ0_g3_2 δ) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    have h24 : (384 : ℝ) ≤ 24 / γ0_g3_2 δ := by rw [le_div_iff₀ hγ_pos]; linarith
    linarith [exp_one_lt_30_div_11]
  have h1 : 2 / γ0_g3_2 δ < 8 / (γ0_g3_2 δ) ^ 2 := by
    rw [div_lt_div_iff₀ hγ_pos (sq_pos_of_pos hγ_pos)]; nlinarith
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 8) (sq_pos_of_pos hγ_pos)]

/-- Exact Hoeffding tail bound for Theorem G3-2 (valid for ALL `γ_0 ∈ (0, 1]` and
`m ≥ (8/γ_0^2) ln(24/γ_0)`): `(2/9) m^2 exp(-(1/2) γ_0^2 m) ≤ 1 / (12 γ_0)`. -/
lemma g3_2_tail_bound {γ_0 m_r : ℝ} (hγ_pos : 0 < γ_0) (hγ_le : γ_0 ≤ 1)
    (hm : 8 / γ_0 ^ 2 * Real.log (24 / γ_0) ≤ m_r) :
    (γ_0 / ((3 / 2) * γ_0)) ^ 2 * (m_r ^ 2 / 2) *
      Real.exp (-2 * ((3 / 2) * γ_0 - γ_0) ^ 2 * m_r) ≤ 1 / (12 * γ_0) := by
  have hlog_pos : 0 < Real.log (24 / γ_0) := by
    refine Real.log_pos ?_; rw [one_lt_div hγ_pos]; linarith
  set t : ℝ := (1 / 2) * γ_0 ^ 2 * m_r
  have h4log : 4 * Real.log (24 / γ_0) ≤ t := by
    have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (1 / 2) * γ_0 ^ 2)
    have hlhs : (1 / 2) * γ_0 ^ 2 * (8 / γ_0 ^ 2 * Real.log (24 / γ_0)) = 4 * Real.log (24 / γ_0) := by
      field_simp [hγ_pos.ne']; ring
    dsimp [t]; linarith
  have ht_pos : 0 < t := by linarith
  -- t^2 * exp(-t / 4) ≤ 64 via exp(t / 8) ≥ t / 8
  have hpart1 : t ^ 2 * Real.exp (-t / 4) ≤ 64 := by
    have h1 : t / 8 ≤ Real.exp (t / 8) := by have := Real.add_one_le_exp (t / 8); linarith
    have h2 : (t / 8) ^ 2 ≤ Real.exp (t / 8) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hsq : Real.exp (t / 8) ^ 2 = Real.exp (t / 4) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq] at h2
    have hneg : Real.exp (-t / 4) = (Real.exp (t / 4))⁻¹ := by
      rw [show (-t / 4 : ℝ) = -(t / 4) by ring, Real.exp_neg]
    rw [hneg, inv_eq_one_div, mul_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  -- exp(-(3/4) t) ≤ exp(-3 log(24 / γ_0)) = (γ_0 / 24)^3
  have hpart2 : Real.exp (-(3 / 4) * t) ≤ (γ_0 / 24) ^ 3 := by
    have hle : -(3 / 4) * t ≤ -((3 : ℕ) : ℝ) * Real.log (24 / γ_0) := by push_cast; linarith
    calc Real.exp (-(3 / 4) * t)
        ≤ Real.exp (-((3 : ℕ) : ℝ) * Real.log (24 / γ_0)) := Real.exp_le_exp.mpr hle
      _ = (γ_0 / 24) ^ 3 := by
          rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity),
              inv_eq_one_div, div_pow, one_div_div, div_pow]
  have hprod : t ^ 2 * Real.exp (-t) ≤ γ_0 ^ 3 / 216 := by
    have hexp_split : Real.exp (-t) = Real.exp (-t / 4) * Real.exp (-(3 / 4) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split, ← mul_assoc]
    calc (t ^ 2 * Real.exp (-t / 4)) * Real.exp (-(3 / 4) * t)
        ≤ 64 * (γ_0 / 24) ^ 3 := mul_le_mul hpart1 hpart2 (Real.exp_pos _).le (by norm_num)
      _ = γ_0 ^ 3 / 216 := by ring
  have hrewrite : (γ_0 / ((3 / 2) * γ_0)) ^ 2 * (m_r ^ 2 / 2) *
      Real.exp (-2 * ((3 / 2) * γ_0 - γ_0) ^ 2 * m_r) =
      (8 / (9 * γ_0 ^ 4)) * (t ^ 2 * Real.exp (-t)) := by
    have harg : -2 * ((3 / 2) * γ_0 - γ_0) ^ 2 * m_r = -t := by dsimp [t]; ring
    rw [harg]; dsimp [t]; field_simp [hγ_pos.ne']; ring
  rw [hrewrite]
  calc (8 / (9 * γ_0 ^ 4)) * (t ^ 2 * Real.exp (-t))
      ≤ (8 / (9 * γ_0 ^ 4)) * (γ_0 ^ 3 / 216) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 1 / (243 * γ_0) := by field_simp [hγ_pos.ne']; ring
    _ ≤ 1 / (12 * γ_0) := one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Core extraction for Theorem G3-2 (`E_0 = 1 + δ` for arbitrary `δ ∈ (0, 1]`). -/
theorem g3_2_core_extract {m n : ℕ} (hmn : m ≤ n)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {δ ε Λ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G') Λ)
    (hm_ge : m0_g3_2 δ ≤ (m : ℝ))
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hdisc : ∀ S : Finset (Fin m), γ0_g3_2 δ * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + ε0_g3_2 δ) * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)))
    (hΛ : Λ ≤ ε ^ 2 * γ0_g3_2 δ / (5120 * Real.log (512 / (3 * ε * γ0_g3_2 δ))) *
      (((m : ℝ) - 1) * combDensity G' Finset.univ))
    (hround : 50000 * Real.log (512 / (3 * ε * γ0_g3_2 δ)) / (ε ^ 3 * γ0_g3_2 δ) *
        Real.log (2 * (n : ℝ) + 1) ≤
      ((m : ℝ) - 1) * combDensity G' Finset.univ) :
    ∃ R : Finset (Fin m),
      IsNearlyRegular G' R (1 + ε) ∧
      HasPosMinDeg G' R ∧
      ε * γ0_g3_2 δ / (25 * Real.log (512 / (3 * ε * γ0_g3_2 δ))) * (m : ℝ) < (R.card : ℝ) := by
  set γ_0 : ℝ := γ0_g3_2 δ
  set ε_0 : ℝ := ε0_g3_2 δ
  have hγ_pos : 0 < γ_0 := γ0_g3_2_pos δ
  have hγ_le : γ_0 ≤ 1 / 16 := γ0_g3_2_le hδ0 hδ1
  have hε0_ge3 : 3 ≤ ε_0 := ε0_g3_2_ge_three hδ0 hδ1
  have hprod_q : (1 + ε_0) * γ_0 = 1 / 4 := g3_2_prod_eq_quarter hδ0
  have hm_gt_2g : 2 / γ_0 < (m : ℝ) := lt_of_lt_of_le (m0_g3_2_gt_two_div_γ0 hδ0 hδ1) hm_ge
  have hm_ge2 : 2 ≤ m := by
    have h2 : (32 : ℝ) ≤ 2 / γ_0 := by rw [le_div_iff₀ hγ_pos]; linarith
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    linarith
  set β_cap : ℝ := (3 / 2) * γ_0
  set δ_tail : ℝ := 1 / (12 * γ_0)
  set η_stop : ℝ := (3 / 16) * γ_0
  set L : ℝ := Real.log (512 / (3 * ε * γ_0))
  have h512_ge : (2700 : ℝ) ≤ 512 / (3 * ε * γ_0) := by
    rw [le_div_iff₀ (by positivity)]
    have : ε * γ_0 ≤ 1 / 16 := by nlinarith
    linarith
  have hL_gt1 : 1 < L := by
    dsimp [L]; rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    linarith [exp_one_lt_30_div_11]
  have hL_pos : 0 < L := by linarith
  set α : ℝ := 3 * ε * γ_0 / (64 * L)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt_η : α < η_stop := by
    dsimp [α, η_stop]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hε0 hγ_pos]
  have hβ_lt1 : β_cap < 1 := by dsimp [β_cap]; linarith
  have hα_lt_β : α < β_cap := by dsimp [β_cap, η_stop] at *; linarith
  have hbudget : η_stop + 2 * α < 1 := by dsimp [η_stop] at *; linarith
  set p' : ℝ := combDensity G' Finset.univ
  set ρ' : ℝ := quadDensity G' Finset.univ
  have hmρ'_eq : (m : ℝ) * ρ' = ((m : ℝ) - 1) * p' := by
    dsimp [ρ', p']
    have h := quadDensity_eq_combDensity G' Finset.univ (by simpa using hm_ge2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [h]; field_simp
  have hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, adjMat G' i j) / ((m : ℝ) ^ 2) := by
    dsimp [ρ', quadDensity]
    rw [Fintype.card_fin, doubleEdgeCount_cast_eq_sum_adjMat]
  have hρ'_pos : 0 < ρ' := by
    have : 0 < (m : ℝ) * ρ' := by rw [hmρ'_eq]; exact mul_pos hm1_pos hp'_pos
    nlinarith
  have hcap_sum : 1 + ε_0 + δ_tail = 1 / (2 * β_cap) := by
    have h1e : 1 + ε_0 = 1 / (4 * γ_0) := by
      rw [eq_div_iff (by positivity)]; linarith [hprod_q]
    rw [h1e]; dsimp [δ_tail, β_cap]; field_simp [hγ_pos.ne']; ring
  have hκ_le : Λ / ((m : ℝ) * ρ') ≤ 1 / 1000 := by
    rw [hmρ'_eq, div_le_iff₀ (mul_pos hm1_pos hp'_pos)]
    have hcoeff : ε ^ 2 * γ_0 / (5120 * L) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      have hεsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
      have hprod1 : ε ^ 2 * γ_0 ≤ 1 / 16 := by
        have := mul_le_mul hεsq hγ_le hγ_pos.le zero_le_one; linarith
      linarith only [hprod1, hL_gt1]
    exact le_trans hΛ (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hm1_pos.le hp'_pos.le))
  -- Uniform Shifted B-W2 floor > 7/50 = 0.14 with exact β_cap cancellation at u = (4/3) β_cap
  have hfloor : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ η_stop + α →
      HasFractionalCap (adjMat G') β_cap ((1 + ε_0 + δ_tail) * ρ') →
      (7 / 50 : ℝ) * ρ' < shiftedDensity (adjMat G') Λ S := by
    intro S hη_le hcapS
    set η : ℝ := 1 - (S.card : ℝ) / (m : ℝ)
    have hη_le_q : η ≤ (1 / 4) * β_cap := by
      have h2η : 2 * η_stop = (1 / 4) * β_cap := by dsimp [η_stop, β_cap]; ring
      dsimp [η]; linarith
    have hη_lt_10 : η ≤ 1 / 10 := by dsimp [β_cap] at hη_le_q; linarith
    have hS_pos : 0 < S.card := by
      have h1 : (9 / 10 : ℝ) ≤ (S.card : ℝ) / (m : ℝ) := by dsimp [η] at hη_lt_10; linarith
      have h2 : (0 : ℝ) < (S.card : ℝ) := by have := (le_div_iff₀ hm_r).mp h1; linarith
      exact_mod_cast h2
    have hS_le : S.card ≤ m := by
      have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
    rcases hS_le.eq_or_lt with hSm | hS_lt
    · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rwa [Fintype.card_fin])
      rw [hSuniv]
      have hdiv := shiftedDensity_univ_div hm_pos (adjMat G') Λ ρ' hρ'_def hρ'_pos
      have hgt : (7 / 50 : ℝ) < shiftedDensity (adjMat G') Λ Finset.univ / ρ' := by linarith
      exact (lt_div_iff₀ hρ'_pos).mp hgt
    · set u : ℝ := (4 / 3) * β_cap
      have hu_lt1 : u < 1 := by dsimp [u, β_cap]; linarith
      have hu_eta : η < u := by dsimp [u, β_cap] at *; linarith
      have hcap' : HasFractionalCap (adjMat G') β_cap ((1 + (ε_0 + δ_tail)) * ρ') := by
        convert hcapS using 2; ring
      have hmaster := lemma2_1_master_family hm_pos (adjMat G') (adjMat_symm G') (adjMat_nonneg G')
        Λ β_cap (ε_0 + δ_tail) hspec.1 ρ' hρ'_def hρ'_pos hcap' S hS_pos hS_lt u
        (by dsimp [η] at hu_eta; exact hu_eta) (by dsimp [u, β_cap]; linarith) hu_lt1
      dsimp only at hmaster
      have hη_pos : 0 < η := by
        have hlt : (S.card : ℝ) < (m : ℝ) := by exact_mod_cast hS_lt
        have : (S.card : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_r).mpr hlt
        dsimp [η]; linarith
      have h1η_ge : (9 / 10 : ℝ) ≤ 1 - η := by linarith
      have h1η_le1 : 1 - η ≤ 1 := by linarith
      have hu_sub_η_pos : 0 < u - η := by linarith
      have hfrac1 : u - η ≤ (u - η) / (1 - η) := by
        rw [le_div_iff₀ (by linarith only [h1η_ge])]
        exact mul_le_of_le_one_right hu_sub_η_pos.le h1η_le1
      have hterm_u2 : (1 + (ε_0 + δ_tail)) * u ^ 2 = (8 / 9) * β_cap := by
        have h1 : 1 + (ε_0 + δ_tail) = 1 / (2 * β_cap) := by linarith only [hcap_sum]
        rw [h1]; dsimp [u]; field_simp [show β_cap ≠ 0 by dsimp [β_cap]; positivity]; ring
      have hnum_ge : (7 / 36) * β_cap ≤ (u - η) / (1 - η) - (1 + (ε_0 + δ_tail)) * u ^ 2 := by
        rw [hterm_u2]; dsimp [u] at hfrac1 ⊢; linarith only [hfrac1, hη_le_q]
      have hden_pos : 0 < (u - η) * (1 - u) := mul_pos hu_sub_η_pos (by linarith)
      have hden_le : (u - η) * (1 - u) ≤ (4 / 3) * β_cap := by
        have hu_pos : 0 < u := by dsimp [u, β_cap]; positivity
        have h1 : u - η ≤ u := by linarith
        have h2 : 1 - u ≤ 1 := by linarith
        have h3 : (u - η) * (1 - u) ≤ u * 1 := mul_le_mul h1 h2 (by linarith only [hu_lt1]) hu_pos.le
        dsimp [u] at h3 ⊢; linarith only [h3]
      have hmain_ge : (7 / 48 : ℝ) ≤
          ((u - η) / (1 - η) - (1 + (ε_0 + δ_tail)) * u ^ 2) / ((u - η) * (1 - u)) := by
        have hβ_pos : 0 < β_cap := by dsimp [β_cap]; positivity
        have hratio : ((7 / 36) * β_cap) / ((4 / 3) * β_cap) = 7 / 48 := by
          field_simp [hβ_pos.ne']; ring
        calc (7 / 48 : ℝ) = ((7 / 36) * β_cap) / ((4 / 3) * β_cap) := hratio.symm
          _ ≤ ((7 / 36) * β_cap) / ((u - η) * (1 - u)) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
          _ ≤ ((u - η) / (1 - η) - (1 + (ε_0 + δ_tail)) * u ^ 2) / ((u - η) * (1 - u)) :=
              div_le_div_of_nonneg_right hnum_ge hden_pos.le
      have hκ_term : Λ / ((m : ℝ) * ρ') / (1 - η) ≤ (1 / 1000) / (9 / 10) := by
        have hκ0 : 0 ≤ Λ / ((m : ℝ) * ρ') := div_nonneg hspec.1 (mul_pos hm_r hρ'_pos).le
        calc Λ / ((m : ℝ) * ρ') / (1 - η)
            ≤ (1 / 1000) / (1 - η) := div_le_div_of_nonneg_right hκ_le (by linarith)
          _ ≤ (1 / 1000) / (9 / 10) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1η_ge
      have hnum_check : (7 / 50 : ℝ) < 7 / 48 - (1 / 1000) / (9 / 10) := by norm_num
      have hgt : (7 / 50 : ℝ) < shiftedDensity (adjMat G') Λ S / ρ' := by linarith
      exact (lt_div_iff₀ hρ'_pos).mp hgt
  -- Boosted Case A decay contradiction: C_init * exp(-2 L) < 17/1024 < 7/50
  have hcontra : (1 + (β_cap * (1 - α) / (α * (1 - β_cap))) * (ε_0 + δ_tail)) *
      Real.exp (-(ε / 2) * η_stop / α) ≤ 7 / 50 := by
    set y : ℝ := ε * η_stop
    have hy_pos : 0 < y := by dsimp [y, η_stop]; positivity
    have hy_le1 : y ≤ 1 := by
      dsimp [y, η_stop]
      exact mul_le_one₀ hε1 (by positivity) (by linarith only [hγ_le])
    have h32_eq : 32 / y = 512 / (3 * ε * γ_0) := by
      dsimp [y, η_stop]; field_simp [hε0.ne', hγ_pos.ne']; ring
    have hexp_eq : Real.exp (-(ε / 2) * η_stop / α) = (y / 32) ^ 2 := by
      have harg : -(ε / 2) * η_stop / α = -((2 : ℕ) : ℝ) * Real.log (32 / y) := by
        rw [h32_eq]; dsimp [α, η_stop, L]; field_simp [hε0.ne', hγ_pos.ne', hL_pos.ne']; ring
      rw [harg, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity),
          inv_eq_one_div, div_pow, one_div_div, div_pow]
    rw [hexp_eq]
    have hC_le : 1 + (β_cap * (1 - α) / (α * (1 - β_cap))) * (ε_0 + δ_tail) ≤ 1 + 1 / α := by
      have hβ_pos : 0 < β_cap := by dsimp [β_cap]; positivity
      have hβ_ed : β_cap * (ε_0 + δ_tail) ≤ 1 / 2 := by
        have h1 : β_cap * (1 + ε_0 + δ_tail) = 1 / 2 := by
          rw [hcap_sum]; field_simp [hβ_pos.ne']
        linarith
      have h1β : (1 / 2 : ℝ) ≤ 1 - β_cap := by dsimp [β_cap]; linarith
      have hnum_le : (β_cap * (ε_0 + δ_tail)) * (1 - α) ≤ 1 / 2 := by
        have hnonneg : 0 ≤ β_cap * (ε_0 + δ_tail) := by
          have : 0 ≤ ε_0 + δ_tail := by dsimp [δ_tail]; positivity
          exact mul_nonneg hβ_pos.le this
        have h1 : (β_cap * (ε_0 + δ_tail)) * (1 - α) ≤ β_cap * (ε_0 + δ_tail) :=
          mul_le_of_le_one_right hnonneg (by linarith only [hα_pos])
        linarith only [h1, hβ_ed]
      have hstep : (β_cap * (1 - α) / (α * (1 - β_cap))) * (ε_0 + δ_tail) ≤ 1 / α := by
        have hlhs : (β_cap * (1 - α) / (α * (1 - β_cap))) * (ε_0 + δ_tail) =
            ((β_cap * (ε_0 + δ_tail)) * (1 - α)) / (α * (1 - β_cap)) := by ring
        rw [hlhs, div_le_div_iff₀ (mul_pos hα_pos (by linarith only [h1β])) hα_pos]
        have h1 := mul_le_mul_of_nonneg_right hnum_le hα_pos.le
        have h2 := mul_le_mul_of_nonneg_left h1β hα_pos.le
        linarith only [h1, h2]
      linarith only [hstep]
    have h1α_eq : 1 / α = 4 * Real.log (32 / y) / y := by
      rw [h32_eq]; dsimp [α, y, η_stop, L]; field_simp [hε0.ne', hγ_pos.ne', hL_pos.ne']; ring
    have hlog32_lt4 : Real.log 32 < 4 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have hgt : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have h1 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      have h2 : (32 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
      linarith only [h1, h2]
    have hmul_log : y * Real.log (32 / y) ≤ Real.log 32 :=
      mul_log_div_le_log (by linarith only [exp_one_lt_30_div_11]) hy_pos hy_le1
    have h1 : (1 + 1 / α) * (y / 32) ^ 2 = (y ^ 2 + 4 * (y * Real.log (32 / y))) / 1024 := by
      rw [h1α_eq]; field_simp [hy_pos.ne']; ring
    have hprod := mul_le_mul_of_nonneg_right hC_le (sq_nonneg (y / 32))
    have hysq : y ^ 2 ≤ 1 := pow_le_one₀ hy_pos.le hy_le1
    linarith only [hprod, h1, hysq, hmul_log, hlog32_lt4]
  have hΛ' : Λ ≤ (1 / 20) * ε * (1 / 12) * α * (((m : ℝ) - 1) * combDensity G' Finset.univ) := by
    have heq : (1 / 20 : ℝ) * ε * (1 / 12) * α = ε ^ 2 * γ_0 / (5120 * L) := by
      dsimp [α]; ring
    rw [heq]; exact hΛ
  have hround' : Real.log (2 * (n : ℝ) + 1) ≤
      (ε ^ 2 / 192) * (1 / 12) * α * (((m : ℝ) - 1) * combDensity G' Finset.univ) := by
    have h1 : (ε ^ 2 / 192) * (1 / 12) * α = ε ^ 3 * γ_0 / (49152 * L) := by
      dsimp [α]; ring
    rw [h1]
    have hmul := mul_le_mul_of_nonneg_left hround
      (by positivity : 0 ≤ ε ^ 3 * γ_0 / (50000 * L))
    have hlhs : ε ^ 3 * γ_0 / (50000 * L) *
        (50000 * L / (ε ^ 3 * γ_0) * Real.log (2 * (n : ℝ) + 1)) =
        Real.log (2 * (n : ℝ) + 1) := by field_simp [hε0.ne', hγ_pos.ne', hL_pos.ne']
    have hcoeff : ε ^ 3 * γ_0 / (50000 * L) ≤ ε ^ 3 * γ_0 / (49152 * L) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hL_pos])
    exact le_trans (by linarith only [hmul, hlhs])
      (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hm1_pos.le hp'_pos.le))
  rcases core_extract_decoupled hm_ge2 hmn G' hε0 hε1 hspec hp'_pos
      hγ_pos (by dsimp [β_cap]; linarith only [hγ_pos]) hβ_lt1 (by linarith only [hε0_ge3]) hdisc
      (g3_2_tail_bound hγ_pos (by linarith only [hγ_le]) hm_ge) hα_pos hα_lt_β
      (by dsimp [η_stop]; positivity) hbudget (by norm_num) (by norm_num)
      (by rw [le_div_iff₀ (by linarith only [hε0])]; linarith only [hε1]) hfloor hcontra hΛ' hround' with
    ⟨R, hR_reg, hR_pos, hR_card⟩
  refine ⟨R, hR_reg, hR_pos, ?_⟩
  have h1 : ε * γ_0 / (25 * L) * (m : ℝ) ≤ (1 - ε / 8) * α * (m : ℝ) := by
    have h78 : (7 / 8 : ℝ) ≤ 1 - ε / 8 := by linarith only [hε1]
    have hcoeff : ε * γ_0 / (25 * L) ≤ (7 / 8 : ℝ) * α := by
      dsimp [α]
      rw [show (7 / 8 : ℝ) * (3 * ε * γ_0 / (64 * L)) = 21 * (ε * γ_0) / (512 * L) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < ε * γ_0 * L := mul_pos (mul_pos hε0 hγ_pos) hL_pos
      linarith only [hpos]
    have h2 : (7 / 8 : ℝ) * α ≤ (1 - ε / 8) * α := mul_le_mul_of_nonneg_right h78 hα_pos.le
    exact mul_le_mul_of_nonneg_right (le_trans hcoeff h2) hm_r.le
  exact lt_of_le_of_lt h1 hR_card

/-- **Theorem G3-2(a) (Dense Non-Asymptotic, Arbitrarily Sharp Constant Exponent `E_0 = 1 + δ`).**
For ANY `δ ∈ (0, 1]`, `ε ∈ (0, 1]`, and any finite simple graph `G` on `n ≥ 2` vertices with
`λ_max(PAP) ≤ Λ` and `d(G) ≥ p > 0`, under explicit non-asymptotic floors on `m_lb = p^{1+δ} n`,
there exists a `(1 + ε)`-nearly regular induced subgraph `G[R]` with `δ(G[R]) ≥ 1` and
`|R| > (ε γ_0(δ) / (25 ln(512 / (3 ε γ_0(δ))))) p^{1 + δ} n`. -/
theorem theorem_g3_2_dense_nonasymptotic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {δ ε p Λ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p)
    (hspec : CenteredSpectralCap (adjMat G) Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm_ge : m0_g3_2 δ ≤ p ^ (1 + δ) * (n : ℝ))
    (hΛ : Λ ≤ ε ^ 2 * γ0_g3_2 δ / (5120 * Real.log (512 / (3 * ε * γ0_g3_2 δ))) *
      (p ^ (1 + δ) * (n : ℝ) - 1))
    (hround : 50000 * Real.log (512 / (3 * ε * γ0_g3_2 δ)) / (ε ^ 3 * γ0_g3_2 δ) *
        Real.log (2 * (n : ℝ) + 1) ≤
      p ^ (1 + δ) * (n : ℝ) - 1) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      ε * γ0_g3_2 δ / (25 * Real.log (512 / (3 * ε * γ0_g3_2 δ))) *
        p ^ (1 + δ) * (n : ℝ) < (R.card : ℝ) := by
  have hγ_pos := γ0_g3_2_pos δ
  have hγ_le := γ0_g3_2_le hδ0 hδ1
  have hε0_ge3 := ε0_g3_2_ge_three hδ0 hδ1
  have hprod_lt : (1 + ε0_g3_2 δ) * γ0_g3_2 δ < 1 := by rw [g3_2_prod_eq_quarter hδ0]; norm_num
  have hexp_eq := g3_2_exponent_eq hδ0
  have hmlb_2g : 2 / γ0_g3_2 δ ≤
      p ^ (Real.log (1 / γ0_g3_2 δ) / Real.log (1 + ε0_g3_2 δ)) * (n : ℝ) := by
    rw [hexp_eq]; exact le_trans (m0_g3_2_gt_two_div_γ0 hδ0 hδ1).le hm_ge
  rcases lemma3_1_density_increment G hn hp0 hγ_pos (by linarith) (by linarith)
      hprod_lt hdG hmlb_2g with
    ⟨k, ch, _, _, _, _, hinv, hdiscU⟩
  let U : Finset (Fin n) := ch ⟨k, Nat.lt_succ_self k⟩
  have hU_inv := hinv ⟨k, Nat.lt_succ_self k⟩
  rw [hexp_eq] at hU_inv
  have hm_ge_mlb : p ^ (1 + δ) * (n : ℝ) ≤ (U.card : ℝ) := hU_inv.2.2.1
  have hpU_pos : 0 < combDensity G U := lt_of_lt_of_le (by positivity) hU_inv.2.2.2.1
  have hprod_m1 : p ^ (1 + δ) * (n : ℝ) - 1 ≤ ((U.card : ℝ) - 1) * combDensity G U :=
    hU_inv.2.2.2.2.2
  have hU_le_n : U.card ≤ n := by
    have := Finset.card_le_univ U; rwa [Fintype.card_fin] at this
  let G' := inducedFinGraph G U
  have hspec' : CenteredSpectralCap (adjMat G') Λ := lemma1_1_graph_interlacing G Λ hspec U
  have hp'_eq : combDensity G' Finset.univ = combDensity G U := combDensity_inducedFinGraph G U
  have hdisc' := discrete_cap_inducedFinGraph G U hdiscU
  have hL_pos : 0 < Real.log (512 / (3 * ε * γ0_g3_2 δ)) := by
    refine Real.log_pos ?_; rw [one_lt_div (by positivity)]; nlinarith
  have hΛ' : Λ ≤ ε ^ 2 * γ0_g3_2 δ / (5120 * Real.log (512 / (3 * ε * γ0_g3_2 δ))) *
      (((U.card : ℝ) - 1) * combDensity G' Finset.univ) := by
    rw [hp'_eq]; exact le_trans hΛ (mul_le_mul_of_nonneg_left hprod_m1 (by positivity))
  have hround' : 50000 * Real.log (512 / (3 * ε * γ0_g3_2 δ)) / (ε ^ 3 * γ0_g3_2 δ) *
      Real.log (2 * (n : ℝ) + 1) ≤ ((U.card : ℝ) - 1) * combDensity G' Finset.univ := by
    rw [hp'_eq]; exact le_trans hround hprod_m1
  rcases g3_2_core_extract hU_le_n G' hδ0 hδ1 hε0 hε1 hspec' (le_trans hm_ge hm_ge_mlb)
      (by rwa [hp'_eq]) hdisc' hΛ' hround' with
    ⟨R', hR'_reg, hR'_pos, hR'_card⟩
  refine ⟨liftSubset U R', isNearlyRegular_liftSubset G U R' (1 + ε) hR'_reg,
    hasPosMinDeg_liftSubset G U R' hR'_pos, ?_⟩
  rw [liftSubset_card]
  have h1 : ε * γ0_g3_2 δ / (25 * Real.log (512 / (3 * ε * γ0_g3_2 δ))) *
      p ^ (1 + δ) * (n : ℝ) ≤
      ε * γ0_g3_2 δ / (25 * Real.log (512 / (3 * ε * γ0_g3_2 δ))) * (U.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_ge_mlb
      (by positivity : 0 ≤ ε * γ0_g3_2 δ / (25 * Real.log (512 / (3 * ε * γ0_g3_2 δ))))
    linarith
  linarith

/-- Helper: `2 < n1_g3_2 ε δ'` for all `ε ∈ (0, 1]` and `δ' > 0`. -/
lemma two_lt_n1_g3_2 {ε δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ'0 : 0 < δ') :
    (2 : ℝ) < n1_g3_2 ε δ' := by
  unfold n1_g3_2
  set d : ℝ := min δ' (1 / 2)
  have hd0 : 0 < d := lt_min hδ'0 (by norm_num)
  have hd_le : d ≤ 1 / 2 := min_le_right _ _
  have hγ_pos := γ0_g3_2_pos (d / 2)
  have hγ_le := γ0_g3_2_le (by linarith : 0 < d / 2) (by linarith)
  have hL_gt1 : 1 < Real.log (512 / (3 * ε * γ0_g3_2 (d / 2))) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    have h2700 : (2700 : ℝ) ≤ 512 / (3 * ε * γ0_g3_2 (d / 2)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith [exp_one_lt_30_div_11]
  have hM_ge : 200000 ≤ M2_g3_2 ε d := by
    dsimp [M2_g3_2]
    rw [le_div_iff₀ (by positivity)]
    have h1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
    have h2 : γ0_g3_2 (d / 2) ^ 2 ≤ 1 := pow_le_one₀ hγ_pos.le (by linarith only [hγ_le])
    have hden : d * ε ^ 3 * γ0_g3_2 (d / 2) ^ 2 ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (by linarith only [hd_le]) (pow_nonneg hε0.le 3) h1) (sq_nonneg _) h2
    linarith only [hden, hL_gt1]
  have hlog6M_gt1 : 1 < Real.log (6 * M2_g3_2 ε d) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
    linarith [exp_one_lt_30_div_11]
  have hbase_gt2 : 2 < 2 * M2_g3_2 ε d * Real.log (6 * M2_g3_2 ε d) := by nlinarith
  have hexp_ge1 : (1 : ℝ) ≤ 4 / d := by rw [le_div_iff₀ hd0]; linarith
  calc (2 : ℝ) < 2 * M2_g3_2 ε d * Real.log (6 * M2_g3_2 ε d) := hbase_gt2
    _ = (2 * M2_g3_2 ε d * Real.log (6 * M2_g3_2 ε d)) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (2 * M2_g3_2 ε d * Real.log (6 * M2_g3_2 ε d)) ^ (4 / d) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge1

/-- Analytic helper for Theorem G3-2 sparse dichotomy when `0 < δ' < min β (1/2)`. -/
lemma n1_g3_2_bounds {ε β δ' n_r : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (_hβ0 : 0 < β) (_hβ1 : β ≤ 1)
    (hδ'0 : 0 < δ') (hδ'_lt : δ' < min β (1 / 2))
    (hn : n1_g3_2 ε δ' ≤ n_r) :
    let θ : ℝ := min β (1 / 2)
    let a : ℝ := θ - δ' / 2
    let a' : ℝ := θ - δ'
    let δ : ℝ := δ' / 2
    let p_0 : ℝ := n_r ^ (-a)
    let m_lb : ℝ := p_0 ^ (1 + δ) * n_r
    (2 ≤ n_r) ∧
    (0 < δ ∧ δ ≤ 1) ∧
    (1 + n_r ^ (-(1 - a)) ≤ n_r ^ (a - a')) ∧
    (m_lb = n_r ^ (1 - a * (1 + δ))) ∧
    (0 < p_0) ∧
    (m0_g3_2 δ ≤ m_lb) ∧
    (n_r ^ (1 - β) ≤ ε ^ 2 * γ0_g3_2 δ / (5120 * Real.log (512 / (3 * ε * γ0_g3_2 δ))) * (m_lb - 1)) ∧
    (50000 * Real.log (512 / (3 * ε * γ0_g3_2 δ)) / (ε ^ 3 * γ0_g3_2 δ) *
      Real.log (2 * n_r + 1) ≤ m_lb - 1) ∧
    (n_r ^ a' < ε * γ0_g3_2 δ / (25 * Real.log (512 / (3 * ε * γ0_g3_2 δ))) *
      n_r ^ (1 - a * (1 + δ))) := by
  intro θ a a' δ p_0 m_lb
  have hθ_le_β : θ ≤ β := min_le_left _ _
  have hθ_le_half : θ ≤ 1 / 2 := min_le_right _ _
  have hδ'_lt_half : δ' < 1 / 2 := lt_of_lt_of_le hδ'_lt hθ_le_half
  have hd_eq : min δ' (1 / 2) = δ' := min_eq_left hδ'_lt_half.le
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; linarith
  have hγ_pos : 0 < γ0_g3_2 δ := γ0_g3_2_pos δ
  have hγ_le : γ0_g3_2 δ ≤ 1 / 16 := γ0_g3_2_le hδ_pos hδ_le1
  set γ_0 : ℝ := γ0_g3_2 δ
  set L : ℝ := Real.log (512 / (3 * ε * γ_0))
  have hL_gt1 : 1 < L := by
    dsimp [L]; rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    have h2700 : (2700 : ℝ) ≤ 512 / (3 * ε * γ_0) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith [exp_one_lt_30_div_11]
  have hL_pos : 0 < L := by linarith
  set M : ℝ := M2_g3_2 ε δ'
  have hM_ge : 200000 ≤ M := by
    dsimp [M, M2_g3_2]
    change 200000 ≤ 200000 * L / (δ' * ε ^ 3 * γ_0 ^ 2)
    rw [le_div_iff₀ (by positivity)]
    have h1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
    have h2 : γ_0 ^ 2 ≤ 1 := pow_le_one₀ hγ_pos.le (by linarith only [hγ_le])
    have h3 : δ' * ε ^ 3 * γ_0 ^ 2 ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (by linarith only [hδ'_lt_half]) (pow_nonneg hε0.le 3) h1) (sq_nonneg _) h2
    linarith only [h3, hL_gt1]
  have hlog6M_gt10 : (10 : ℝ) < Real.log (6 * M) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
    have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    have h1 : Real.exp 1 ^ 10 < (30 / 11 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
    have h2 : (30 / 11 : ℝ) ^ 10 < 6 * 200000 := by norm_num
    linarith
  have h2M_pos : 0 < 2 * M * Real.log (6 * M) := by positivity
  have hn_ge_pow : (2 * M * Real.log (6 * M)) ^ (4 / δ') ≤ n_r := by
    unfold n1_g3_2 at hn; simpa only [hd_eq] using hn
  have hn_pos : 0 < n_r := lt_of_lt_of_le (Real.rpow_pos_of_pos h2M_pos _) hn_ge_pow
  set x : ℝ := n_r ^ (δ' / 4)
  have hx_ge : 2 * M * Real.log (6 * M) ≤ x := by
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos h2M_pos _).le hn_ge_pow (by positivity : 0 ≤ δ' / 4)
    rw [← Real.rpow_mul h2M_pos.le] at h1
    have hcancel : (4 / δ') * (δ' / 4) = 1 := by field_simp
    rw [hcancel, Real.rpow_one] at h1
    exact h1
  have hx_gt_20M : 20 * M < x := by nlinarith
  have hx_gt_4M : 4000000 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hn_eq_xpow : n_r = x ^ (4 / δ') := by
    dsimp [x]; rw [← Real.rpow_mul hn_pos.le]
    have hcancel : (δ' / 4) * (4 / δ') = 1 := by field_simp
    rw [hcancel, Real.rpow_one]
  have hn_gt1 : 1 < n_r := by
    rw [hn_eq_xpow]; exact Real.one_lt_rpow (by linarith) (by positivity)
  have hn_ge2 : 2 ≤ n_r := le_trans (two_lt_n1_g3_2 hε0 hε1 hδ'0).le hn
  -- Crucial exponent inequalities from a = θ - δ'/2, δ = δ'/2, θ ≤ 1/2:
  have ha_mul_lt : a * (1 + δ) < θ - δ' / 4 := by
    dsimp [a, δ]; nlinarith
  have hσ_gt : δ' / 4 < β - a * (1 + δ) := by linarith
  have h1_sub_gt : δ' / 4 < 1 - a * (1 + δ) := by linarith
  have hgap_gt : δ' / 4 < (1 - a * (1 + δ)) - a' := by dsimp [a']; linarith
  -- (1) Case 1: 1 + n^(-(1-a)) < 2 < 1 + 2 log x ≤ n^(a - a')
  have hcase1 : 1 + n_r ^ (-(1 - a)) ≤ n_r ^ (a - a') := by
    have h1a_pos : 0 < 1 - a := by dsimp [a]; linarith
    have hneg_le1 : n_r ^ (-(1 - a)) ≤ 1 := by
      calc n_r ^ (-(1 - a)) ≤ n_r ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
        _ = 1 := Real.rpow_zero _
    have hlogx_gt1 : 1 < Real.log x := by
      rw [← Real.exp_lt_exp, Real.exp_log hx_pos]; linarith [exp_one_lt_30_div_11]
    have hprod_gt1 : 1 < (a - a') * Real.log n_r := by
      have hlogn : Real.log n_r = (4 / δ') * Real.log x := by
        rw [hn_eq_xpow, Real.log_rpow hx_pos]
      rw [hlogn]
      have hcancel : (a - a') * (4 / δ') = 2 := by dsimp [a, a']; field_simp; ring
      have : (a - a') * ((4 / δ') * Real.log x) = 2 * Real.log x := by
        rw [← mul_assoc, hcancel]
      linarith
    have hexp_ge : 1 + (a - a') * Real.log n_r ≤ n_r ^ (a - a') := by
      rw [Real.rpow_def_of_pos hn_pos]
      have h := Real.add_one_le_exp (Real.log n_r * (a - a'))
      linarith [mul_comm (Real.log n_r) (a - a')]
    linarith
  -- (2) Exact m_lb = n^(1 - a(1 + δ))
  have hmlb_eq : m_lb = n_r ^ (1 - a * (1 + δ)) := by
    dsimp [m_lb, p_0]
    rw [← Real.rpow_mul hn_pos.le]
    conv_rhs => rw [show (1 - a * (1 + δ) : ℝ) = (-a) * (1 + δ) + 1 by ring]
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  have hp0_pos : 0 < p_0 := Real.rpow_pos_of_pos hn_pos _
  have hmlb_ge_x : x ≤ m_lb := by
    rw [hmlb_eq]; dsimp [x]
    exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le h1_sub_gt.le
  have hmlb_sub1 : m_lb / 2 ≤ m_lb - 1 := by linarith
  -- (3) m0_g3_2 δ ≤ M < x ≤ m_lb
  have hm0_le : m0_g3_2 δ ≤ m_lb := by
    have hlog24_le : Real.log (24 / γ_0) ≤ L := by
      dsimp [L]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hγ_pos (by positivity)]
      nlinarith
    have h1 : m0_g3_2 δ ≤ M := by
      unfold m0_g3_2
      change 8 / γ_0 ^ 2 * Real.log (24 / γ_0) ≤ 200000 * L / (δ' * ε ^ 3 * γ_0 ^ 2)
      have hden_le : δ' * ε ^ 3 ≤ 1 :=
        mul_le_one₀ (by linarith only [hδ'_lt_half]) (pow_nonneg hε0.le 3) (pow_le_one₀ hε0.le hε1)
      have h2 : 8 / γ_0 ^ 2 * Real.log (24 / γ_0) ≤ 200000 * L / γ_0 ^ 2 := by
        have : 8 / γ_0 ^ 2 * Real.log (24 / γ_0) = 8 * Real.log (24 / γ_0) / γ_0 ^ 2 := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith only [hlog24_le, hL_pos]) (sq_nonneg _)
      have h3 : 200000 * L / γ_0 ^ 2 ≤ 200000 * L / (δ' * ε ^ 3 * γ_0 ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_of_le_one_left (sq_nonneg _) hden_le)
      linarith only [h2, h3]
    linarith only [h1, hx_gt_20M, hmlb_ge_x, hM_ge]
  -- (4) Spectral hypothesis: m_lb / n^(1 - β) = n^(β - a(1 + δ)) ≥ x > 20 M
  have hspec_ok : n_r ^ (1 - β) ≤ ε ^ 2 * γ_0 / (5120 * L) * (m_lb - 1) := by
    have hratio_ge : x * n_r ^ (1 - β) ≤ m_lb := by
      rw [hmlb_eq]; dsimp [x]; rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
    have hM_lb : 5120 * L / (ε ^ 2 * γ_0) < x / 2 := by
      have h1 : 5120 * L / (ε ^ 2 * γ_0) ≤ M := by
        dsimp [M, M2_g3_2]
        change 5120 * L / (ε ^ 2 * γ_0) ≤ 200000 * L / (δ' * ε ^ 3 * γ_0 ^ 2)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : δ' * ε * γ_0 ≤ 1 :=
          mul_le_one₀ (mul_le_one₀ (by linarith only [hδ'_lt_half]) hε0.le hε1) hγ_pos.le
            (by linarith only [hγ_le])
        have hprod : 5120 * L * (δ' * ε ^ 3 * γ_0 ^ 2) =
            (5120 * (δ' * ε * γ_0)) * (L * ε ^ 2 * γ_0) := by ring
        have hrhs : 200000 * L * (ε ^ 2 * γ_0) = 200000 * (L * ε ^ 2 * γ_0) := by ring
        rw [hprod, hrhs]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h2 : 2 / x < ε ^ 2 * γ_0 / (5120 * L) := by
      have hpos1 : 0 < 5120 * L / (ε ^ 2 * γ_0) := by positivity
      have hinv := one_div_lt_one_div_of_lt hpos1 hM_lb
      have hlhs : 1 / (x / 2) = 2 / x := by field_simp [hx_pos.ne']
      have hrhs : 1 / (5120 * L / (ε ^ 2 * γ_0)) = ε ^ 2 * γ_0 / (5120 * L) := by
        field_simp [hε0.ne', hγ_pos.ne', hL_pos.ne']
      linarith
    have h3 : n_r ^ (1 - β) ≤ m_lb / x := (le_div_iff₀ hx_pos).mpr (by linarith only [hratio_ge])
    have h4 : m_lb / x = (2 / x) * (m_lb / 2) := by field_simp [hx_pos.ne']
    have h5 := mul_lt_mul_of_pos_right h2 (by positivity : 0 < m_lb / 2)
    have hfac : 0 ≤ ε ^ 2 * γ_0 / (5120 * L) := by positivity
    have h6 := mul_le_mul_of_nonneg_left hmlb_sub1 hfac
    linarith only [h3, h4, h5, h6]
  -- (5) Rounding hypothesis
  have hround_ok : 50000 * L / (ε ^ 3 * γ_0) * Real.log (2 * n_r + 1) ≤ m_lb - 1 := by
    have hcl := claim_x_div_log_3x (by linarith only [hM_ge] : 1 ≤ M) hx_ge
    have hlog3x_pos : 0 < Real.log (3 * x) := Real.log_pos (by linarith only [hx_gt_4M])
    have hlt_x : M * Real.log (3 * x) < x := (lt_div_iff₀ hlog3x_pos).mp hcl
    have hs_gt1 : (1 : ℝ) < 4 / δ' := by rw [one_lt_div hδ'0]; linarith only [hδ'_lt_half]
    have hlog2n1 := log_two_n_add_one_lt_mul_log_three_x (by linarith only [hx_gt_4M]) hn_ge2 hs_gt1 hn_eq_xpow
    have hfac : 0 < 50000 * L / (ε ^ 3 * γ_0) := by positivity
    have h1 : 50000 * L / (ε ^ 3 * γ_0) * ((4 / δ') * Real.log (3 * x)) ≤
        (M * Real.log (3 * x)) / 2 := by
      have hlhs : 50000 * L / (ε ^ 3 * γ_0) * ((4 / δ') * Real.log (3 * x)) =
          γ_0 * (M * Real.log (3 * x)) := by
        dsimp [M, M2_g3_2]
        change 50000 * L / (ε ^ 3 * γ_0) * ((4 / δ') * Real.log (3 * x)) =
            γ_0 * (200000 * L / (δ' * ε ^ 3 * γ_0 ^ 2) * Real.log (3 * x))
        field_simp [hδ'0.ne', hε0.ne', hγ_pos.ne']; ring
      rw [hlhs]
      have hpos : 0 < M * Real.log (3 * x) := by positivity
      have hγ_half : γ_0 ≤ 1 / 2 := by linarith only [hγ_le]
      have hmul := mul_le_mul_of_nonneg_right hγ_half hpos.le
      linarith only [hmul]
    have h2 := mul_lt_mul_of_pos_left hlog2n1 hfac
    linarith only [h1, h2, hlt_x, hmlb_ge_x, hmlb_sub1]
  -- (6) Branch 2 strictly beats n^(a'): n^((1 - a(1+δ)) - a') ≥ x > M > 25 L / (ε γ_0)
  have hbranch2_beat : n_r ^ a' < ε * γ_0 / (25 * L) * n_r ^ (1 - a * (1 + δ)) := by
    have h25_lt_x : 25 * L / (ε * γ_0) < x := by
      have h1 : 25 * L / (ε * γ_0) ≤ M := by
        dsimp [M, M2_g3_2]
        change 25 * L / (ε * γ_0) ≤ 200000 * L / (δ' * ε ^ 3 * γ_0 ^ 2)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : δ' * ε ^ 2 * γ_0 ≤ 1 :=
          mul_le_one₀ (mul_le_one₀ (by linarith only [hδ'_lt_half]) (sq_nonneg ε) (pow_le_one₀ hε0.le hε1))
            hγ_pos.le (by linarith only [hγ_le])
        have hlhs : 25 * L * (δ' * ε ^ 3 * γ_0 ^ 2) = (25 * (δ' * ε ^ 2 * γ_0)) * (L * ε * γ_0) := by
          ring
        have hrhs : 200000 * L * (ε * γ_0) = 200000 * (L * ε * γ_0) := by ring
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hx_le_gap : x ≤ n_r ^ ((1 - a * (1 + δ)) - a') := by
      dsimp [x]; exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le hgap_gt.le
    have h1 : 1 < ε * γ_0 / (25 * L) * n_r ^ ((1 - a * (1 + δ)) - a') := by
      have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le h25_lt_x hx_le_gap)
        (by positivity : 0 < ε * γ_0 / (25 * L))
      have hlhs : ε * γ_0 / (25 * L) * (25 * L / (ε * γ_0)) = 1 := by
        field_simp [hε0.ne', hγ_pos.ne', hL_pos.ne']
      linarith
    have hmul := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hn_pos a')
    have hrhs : ε * γ_0 / (25 * L) * n_r ^ ((1 - a * (1 + δ)) - a') * n_r ^ a' =
        ε * γ_0 / (25 * L) * n_r ^ (1 - a * (1 + δ)) := by
      rw [mul_assoc, ← Real.rpow_add hn_pos]; ring_nf
    linarith
  exact ⟨hn_ge2, ⟨hδ_pos, hδ_le1⟩, hcase1, hmlb_eq, hp0_pos, hm0_le, hspec_ok, hround_ok,
         hbranch2_beat⟩

/-- **Theorem G3-2(b) (Sparse Dichotomy — Optimal `ε`-Independent Exponent `min(β, 1/2) - δ'`).**
For any `ε ∈ (0, 1]`, `β ∈ (0, 1]`, `0 < δ' < min(β, 1/2)`, and `n ≥ n1_g3_2 ε δ'`:
either `G` contains an independent set `I` of size `≥ n^{min(β, 1/2) - δ'}`, OR a positive-degree
`(1 + ε)`-nearly regular induced subgraph `G[R]` strictly larger than `n^{min(β, 1/2) - δ'}`. -/
theorem theorem_g3_2_sparse_dichotomy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ'0 : 0 < δ') (hδ'_lt : δ' < min β (1 / 2))
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_g3_2 ε δ' ≤ (n : ℝ)) :
    (∃ I : Finset (Fin n), IsIndepSet G I ∧ (n : ℝ) ^ (min β (1 / 2) - δ') ≤ (I.card : ℝ)) ∨
    (∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      (n : ℝ) ^ (min β (1 / 2) - δ') < (R.card : ℝ)) := by
  rcases n1_g3_2_bounds hε0 hε1 hβ0 hβ1 hδ'0 hδ'_lt hn1 with
    ⟨hn2_r, ⟨hδ_pos, hδ_le1⟩, hcase1, hmlb_eq, hp0_pos, hm0_le, hspec_ok, hround_ok, hbeat⟩
  have hn2 : 2 ≤ n := by exact_mod_cast hn2_r
  set a : ℝ := min β (1 / 2) - δ' / 2
  by_cases hsparse : combDensity G Finset.univ < (n : ℝ) ^ (-a)
  · left
    exact turan_beats_target G hn2 hsparse hcase1
  · right
    push Not at hsparse
    rcases theorem_g3_2_dense_nonasymptotic G hn2 hδ_pos hδ_le1 hε0 hε1 hp0_pos hspec hsparse
        hm0_le hspec_ok hround_ok with
      ⟨R, hR_reg, hR_pos, hR_card⟩
    have hR_card' : ε * γ0_g3_2 (δ' / 2) / (25 * Real.log (512 / (3 * ε * γ0_g3_2 (δ' / 2)))) *
        (n : ℝ) ^ (1 - a * (1 + δ' / 2)) < (R.card : ℝ) := by
      have : ε * γ0_g3_2 (δ' / 2) / (25 * Real.log (512 / (3 * ε * γ0_g3_2 (δ' / 2)))) *
          ((n : ℝ) ^ (-a)) ^ (1 + δ' / 2) * (n : ℝ) =
          ε * γ0_g3_2 (δ' / 2) / (25 * Real.log (512 / (3 * ε * γ0_g3_2 (δ' / 2)))) *
          (((n : ℝ) ^ (-a)) ^ (1 + δ' / 2) * (n : ℝ)) := by ring
      rw [this, hmlb_eq] at hR_card
      exact hR_card
    exact ⟨R, hR_reg, hR_pos, lt_trans hbeat hR_card'⟩

/-- **Theorem G3-2(b) (Unconditional Optimal `ε`-Independent Sparse Bound `f(G, 1+ε) ≥ n^{min(β, 1/2) - δ'}`).**
Holds for ALL `ε ∈ (0, 1]`, ALL `β ∈ (0, 1]`, ALL `δ' > 0`, and ALL `n ≥ n1_g3_2 ε δ'`. -/
theorem theorem_g3_2_sparse_unconditional {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ'0 : 0 < δ')
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_g3_2 ε δ' ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (min β (1 / 2) - δ') ≤ (R.card : ℝ) := by
  by_cases hlt : δ' < min β (1 / 2)
  · rcases theorem_g3_2_sparse_dichotomy G hε0 hε1 hβ0 hβ1 hδ'0 hlt hspec hn1 with
      ⟨I, hI_ind, hI_card⟩ | ⟨R, hR_reg, _, hR_card⟩
    · exact ⟨I, isNearlyRegular_of_isIndepSet G I (1 + ε) hI_ind, hI_card⟩
    · exact ⟨R, hR_reg, hR_card.le⟩
  · push Not at hlt
    have hn_gt2 : (2 : ℝ) < (n : ℝ) := lt_of_lt_of_le (two_lt_n1_g3_2 hε0 hε1 hδ'0) hn1
    have hn_pos : 0 < n := by
      have : (1 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    let R : Finset (Fin n) := {⟨0, hn_pos⟩}
    have hR_ind : IsIndepSet G R := by
      intro u hu v hv hadj
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj
      exact G.loopless.irrefl _ hadj
    refine ⟨R, isNearlyRegular_of_isIndepSet G R (1 + ε) hR_ind, ?_⟩
    rw [Finset.card_singleton, Nat.cast_one]
    calc (n : ℝ) ^ (min β (1 / 2) - δ') ≤ (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 := Real.rpow_zero _

end TheoremG3_2

end M1SpecAKS

