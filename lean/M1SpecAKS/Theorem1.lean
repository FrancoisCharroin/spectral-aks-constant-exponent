import M1SpecAKS.Theorem1Core

/-!
# Theorem 1 — Complete Unilateral Spectral AKS Suite (`G3-1`–`G3-5`, `(AC)`, & `F3` Core)

Re-exports the Sprint 1 constant-exponent theorems from `M1SpecAKS.Theorem1Core`:
- `G3-1` (`E_0 = 2`, dense `f^+ > (ε/(92 ln(40/ε))) p^2 n`, sparse `f ≥ n^{β/4}`)
- `G3-3` (`E_0 < 23`, dense `f^+ > (ε/(37 ln(16/ε))) p^{23} n`, sparse `f ≥ n^{β/35}`)
- `G3-2` (`E_0 = 1 + δ`, dense `f^+`, sparse `f ≥ n^{min(β, 1/2) - δ'}`)

And unconditionally formalizes on finite `SimpleGraph (Fin n)`:
1. **Lemma P.3(2) (`lemma_p3_2_adaptive_density_increment`):** Adaptive-scale combinatorial
   density increment yielding the all-scale discrete cap `(AC)` down to `|S| = 2`.
2. **Theorem 1(3a) (`G3-4`):** Log-free linear mass `α = ε/24`, `E ≤ 46/ε`, `m_0^{(4)}(ε) =
   16 ln(1800/ε)`, dense `f^+ > (1/28) ε p^{46/ε} n`, sparse `f ≥ n^{β ε / 69}`.
3. **Theorem 1(3b) (`G3-5`):** Zero-increment adaptive-cap core for any `E ≥ 240/ε` with
   `α_5(ε) = (1/12) √(ε/L)`, `L = 1 + ln(1/ε)`, `m_0^{(5)}(ε)`, plus dense & sparse corollaries.
4. **Exact `F3` Core (`core_extract_f3_from_discrete_cap` / `core_extract_f3_from_all_scale_cap`):**
   Exact `C_sp(ε)` baseline extraction (`|R| > (1/10) √ε m`) via Proposition 1.2's three-zone
   peeling engine, shared by Theorem 2(2.2) and Theorem 3(2B).
-/

open Finset BigOperators

namespace M1SpecAKS

/-! ## Elementary Exponential & Logarithm Helpers -/

section ElemAnalytic

/-- Elementary bound `exp x - 1 ≤ x / (1 - x)` for all `x < 1`. -/
lemma exp_sub_one_le_div {x : ℝ} (hx1 : x < 1) :
    Real.exp x - 1 ≤ x / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp_le : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ h1x]
    have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have heq : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
  linarith

/-- Elementary bound `x / (1 + x) ≤ log (1 + x)` for all `x > 0`. -/
lemma div_one_add_le_log_one_add {x : ℝ} (hx : 0 < x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hid : -(1 + x)⁻¹ + 1 = x / (1 + x) := by field_simp; ring
  linarith

/-- Elementary bound `exp (-t) ≤ 1 - 0.63 * t` for all `t ∈ [0, 1]`. -/
lemma exp_neg_le_one_sub_063 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-t) ≤ 1 - 0.63 * t := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos t)]
  have hsum := Real.sum_le_exp_of_nonneg ht0 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    Nat.cast_one, pow_zero, div_one, pow_one, zero_add] at hsum
  have h1t : 0 ≤ 1 - 0.63 * t := by linarith
  have hpoly : 1 ≤ (1 - 0.63 * t) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) := by
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have ht3 : t ^ 3 ≤ t := by nlinarith
    have ht4 : t ^ 4 ≤ t := by nlinarith
    have hdiff : (1 - 0.63 * t) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) - 1 =
        t * (0.37 - 0.13 * t - (0.63 / 2 - 1 / 6) * t ^ 2 - (0.63 / 6 - 1 / 24) * t ^ 3 -
          (0.63 / 24) * t ^ 4) := by ring
    have hbrack : 0 ≤ 0.37 - 0.13 * t - (0.63 / 2 - 1 / 6) * t ^ 2 -
        (0.63 / 6 - 1 / 24) * t ^ 3 - (0.63 / 24) * t ^ 4 := by
      have : t ^ 2 ≤ 1 := by nlinarith
      have : t ^ 3 ≤ 1 := by nlinarith
      have : t ^ 4 ≤ 1 := by nlinarith
      linarith
    have hnonneg : 0 ≤ t * (0.37 - 0.13 * t - (0.63 / 2 - 1 / 6) * t ^ 2 -
        (0.63 / 6 - 1 / 24) * t ^ 3 - (0.63 / 24) * t ^ 4) := mul_nonneg ht0 hbrack
    linarith
  have hmul : (1 - 0.63 * t) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) ≤
      (1 - 0.63 * t) * Real.exp t := by
    have hsum' : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ Real.exp t := by linarith
    exact mul_le_mul_of_nonneg_left hsum' h1t
  linarith

/-- Elementary bound `t - 2 ln t ≥ 2 - 2 ln 2` for all `t > 0`. -/
lemma sub_two_log_ge {t : ℝ} (ht : 0 < t) :
    2 - 2 * Real.log 2 ≤ t - 2 * Real.log t := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div ht.ne' (by norm_num)] at h
  linarith

/-- Helper: `log 4 < 46 / 33`. -/
lemma log_four_lt_46_div_33 : Real.log 4 < 46 / 33 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have hexp1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (4 : ℝ) ^ 33 < Real.exp (46 / 33 : ℝ) ^ 33 := by
    rw [← Real.exp_nat_mul]
    have h46 : (33 : ℕ) * (46 / 33 : ℝ) = 46 := by norm_num
    rw [h46]
    have he46 : Real.exp 46 = Real.exp 1 ^ 46 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he46]
    have h1 : (271 / 100 : ℝ) ^ 46 < Real.exp 1 ^ 46 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have h2 : (4 : ℝ) ^ 33 < (271 / 100 : ℝ) ^ 46 := by norm_num
    linarith
  by_contra hge
  push Not at hge
  have hle : Real.exp (46 / 33 : ℝ) ^ 33 ≤ (4 : ℝ) ^ 33 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hge 33
  linarith

/-- Helper: `log 24 < 16 / 5` (i.e. `24^5 < e^16`). -/
lemma log_24_lt : Real.log 24 < 16 / 5 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have hexp1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (24 : ℝ) ^ 5 < Real.exp (16 / 5 : ℝ) ^ 5 := by
    rw [← Real.exp_nat_mul]
    have h16 : (5 : ℕ) * (16 / 5 : ℝ) = 16 := by norm_num
    rw [h16]
    have he16 : Real.exp 16 = Real.exp 1 ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he16]
    have h1 : (271 / 100 : ℝ) ^ 16 < Real.exp 1 ^ 16 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have h2 : (24 : ℝ) ^ 5 < (271 / 100 : ℝ) ^ 16 := by norm_num
    linarith
  by_contra hge
  push Not at hge
  have hle : Real.exp (16 / 5 : ℝ) ^ 5 ≤ (24 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hge 5
  linarith

/-- Helper: `log 12 < 5 / 2` (i.e. `12^2 = 144 < e^5`). -/
lemma log_12_lt : Real.log 12 < 5 / 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have hexp1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (12 : ℝ) ^ 2 < Real.exp (5 / 2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h5 : (2 : ℕ) * (5 / 2 : ℝ) = 5 := by norm_num
    rw [h5]
    have he5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he5]
    have h1 : (271 / 100 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have h2 : (12 : ℝ) ^ 2 < (271 / 100 : ℝ) ^ 5 := by norm_num
    linarith
  nlinarith [Real.exp_pos (5 / 2 : ℝ)]

/-- Tight lower bound `453 / 160 < log (12 √2)` (`2.83125 < 2.83148`), certifying
`C_sp ε > 120.8 / ε` on `(0, 1]`. -/
lemma log_12sqrt2_gt_453_div_160 : (453 / 160 : ℝ) < Real.log (12 * Real.sqrt 2) := by
  rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
  have hsq : Real.exp (453 / 160 : ℝ) ^ 2 < (12 * Real.sqrt 2) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (453 / 160 : ℝ) = 6 - 27 / 80 by norm_num,
        Real.exp_sub, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [div_lt_iff₀ (Real.exp_pos _)]
    have hexp1_hi : Real.exp 1 < 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
    have he6 : Real.exp 6 < (2718281829 / 1000000000 : ℝ) ^ 6 := by
      have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h6]
      exact pow_lt_pow_left₀ hexp1_hi (Real.exp_pos 1).le (by norm_num)
    have htail : ∑ i ∈ Finset.range 5, (27 / 80 : ℝ) ^ i / (i.factorial : ℝ) ≤
        Real.exp (27 / 80 : ℝ) :=
      Real.sum_le_exp_of_nonneg (by norm_num) 5
    have hsum_val : (14014 / 10000 : ℝ) <
        ∑ i ∈ Finset.range 5, (27 / 80 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have hnum : (2718281829 / 1000000000 : ℝ) ^ 6 < 12 ^ 2 * 2 * (14014 / 10000 : ℝ) := by
      norm_num
    nlinarith
  nlinarith [Real.exp_pos (453 / 160 : ℝ), Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- Tight lower bound `439 / 85 < log 175`, certifying `m0_F3 ε > 4462` on `(0, 1]`. -/
lemma log_175_gt_439_div_85 : (439 / 85 : ℝ) < Real.log 175 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  rw [show (439 / 85 : ℝ) = 6 - 71 / 85 by norm_num, Real.exp_sub]
  rw [div_lt_iff₀ (Real.exp_pos _)]
  have hexp1_hi : Real.exp 1 < 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
  have he6 : Real.exp 6 < (2718281829 / 1000000000 : ℝ) ^ 6 := by
    have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    exact pow_lt_pow_left₀ hexp1_hi (Real.exp_pos 1).le (by norm_num)
  have htail : ∑ i ∈ Finset.range 8, (71 / 85 : ℝ) ^ i / (i.factorial : ℝ) ≤
      Real.exp (71 / 85 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 8
  have hsum_val : (23054 / 10000 : ℝ) <
      ∑ i ∈ Finset.range 8, (71 / 85 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hnum : (2718281829 / 1000000000 : ℝ) ^ 6 < 175 * (23054 / 10000 : ℝ) := by
    norm_num
  nlinarith

end ElemAnalytic

/-! ## Section 1: Lemma P.3(2) — Adaptive-Scale Combinatorial Density Increment `(AC)` -/

section AdaptiveDensityIncrement

/-- **All-Scale Discrete Cap `(AC)`** on `G[U]` at parameter `E > 0`:
every subset `S ⊆ U` with `|S| ≥ 2` obeys `d(G[S]) ≤ d(G[U]) (|U| / |S|)^{1/E}`,
written without division as `2 e_G(S) ≤ d(G[U]) (|U|/|S|)^{1/E} |S|(|S|-1)`. -/
def HasAllScaleCap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (E : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S ⊆ U → 2 ≤ S.card →
    (doubleEdgeCount G S : ℝ) ≤
      combDensity G U * ((U.card : ℝ) / (S.card : ℝ)) ^ (1 / E) *
        ((S.card : ℝ) * ((S.card : ℝ) - 1))

/-- Equivalently in combinatorial-density form: `combDensity G S ≤ combDensity G U * (|U|/|S|)^{1/E}`. -/
lemma hasAllScaleCap_combDensity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U S : Finset (Fin n)} {E : ℝ}
    (hac : HasAllScaleCap G U E) (hSU : S ⊆ U) (hS2 : 2 ≤ S.card) :
    combDensity G S ≤ combDensity G U * ((U.card : ℝ) / (S.card : ℝ)) ^ (1 / E) := by
  unfold combDensity
  have hS2r : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
  have hden : 0 < (S.card : ℝ) * ((S.card : ℝ) - 1) := by nlinarith
  exact (div_le_iff₀ hden).mpr (hac S hSU hS2)

/-- Reindexing preserves `(AC)` from `G[U]` to `inducedFinGraph G U`. -/
lemma hasAllScaleCap_inducedFinGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U : Finset (Fin n)} {E : ℝ} (hac : HasAllScaleCap G U E) :
    HasAllScaleCap (inducedFinGraph G U) Finset.univ E := by
  intro S _ hS2
  let S' := liftSubset U S
  have hS'_sub : S' ⊆ U := liftSubset_subset U S
  have hS'_card : S'.card = S.card := liftSubset_card U S
  rw [doubleEdgeCount_liftSubset G U S, combDensity_inducedFinGraph G U,
      Finset.card_univ, Fintype.card_fin, ← hS'_card]
  exact hac S' hS'_sub (by rwa [hS'_card])

/-- Monotonicity of `(AC)` in `E`: larger `E₂ ≥ E₁ > 0` implies tighter cap at `E₁`. -/
lemma hasAllScaleCap_mono_E {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U : Finset (Fin n)} {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE12 : E₁ ≤ E₂)
    (hac : HasAllScaleCap G U E₂) :
    HasAllScaleCap G U E₁ := by
  intro S hSU hS2
  have hS2r : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
  have hSU_card : (S.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card hSU
  have hrat_ge1 : (1 : ℝ) ≤ (U.card : ℝ) / (S.card : ℝ) :=
    (one_le_div (by linarith)).mpr hSU_card
  have hexp_le : 1 / E₂ ≤ 1 / E₁ := one_div_le_one_div_of_le hE₁ hE12
  have hrpow_le : ((U.card : ℝ) / (S.card : ℝ)) ^ (1 / E₂) ≤
      ((U.card : ℝ) / (S.card : ℝ)) ^ (1 / E₁) :=
    Real.rpow_le_rpow_of_exponent_le hrat_ge1 hexp_le
  have hdU0 : 0 ≤ combDensity G U :=
    combDensity_nonneg G U (le_trans hS2 (Finset.card_le_card hSU))
  have hfac0 : 0 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hrpow_le hdU0
  have h2 := mul_le_mul_of_nonneg_right h1 hfac0
  exact le_trans (hac S hSU hS2) h2

/-- Extracting a fixed-scale discrete cap at any `γ_0 ∈ (0, 1]` from `(AC)` at `E > 0`. -/
lemma hasAllScaleCap_to_fixed_cap {m : ℕ} (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {E γ_0 : ℝ} (hE0 : 0 < E) (hγ0 : 0 < γ_0) (hm_2g : 2 / γ_0 ≤ (m : ℝ))
    (hac : HasAllScaleCap G' Finset.univ E) :
    ∀ S : Finset (Fin m), γ_0 * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 / γ_0) ^ (1 / E) * combDensity G' Finset.univ *
          ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
  intro S hS_size
  have hS2r : (2 : ℝ) ≤ (S.card : ℝ) := by
    have h1 : 2 ≤ γ_0 * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm_2g hγ0.le
      rwa [mul_div_cancel₀ _ hγ0.ne'] at this
    linarith
  have hS2 : 2 ≤ S.card := by exact_mod_cast hS2r
  have hbase := hac S (Finset.subset_univ S) hS2
  rw [Finset.card_univ, Fintype.card_fin] at hbase
  have hrat_le : (m : ℝ) / (S.card : ℝ) ≤ 1 / γ_0 := by
    rw [div_le_div_iff₀ (by linarith) hγ0]; linarith
  have hrpow_le : ((m : ℝ) / (S.card : ℝ)) ^ (1 / E) ≤ (1 / γ_0) ^ (1 / E) :=
    Real.rpow_le_rpow (by positivity) hrat_le (by positivity)
  have hm2 : 2 ≤ m := le_trans hS2 (by simpa using Finset.card_le_univ S)
  have hd0 : 0 ≤ combDensity G' Finset.univ := combDensity_nonneg G' Finset.univ (by simpa using hm2)
  have hfac0 : 0 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by nlinarith
  have h1 : combDensity G' Finset.univ * ((m : ℝ) / (S.card : ℝ)) ^ (1 / E) ≤
      (1 / γ_0) ^ (1 / E) * combDensity G' Finset.univ := by
    have := mul_le_mul_of_nonneg_left hrpow_le hd0; linarith
  exact le_trans hbase (mul_le_mul_of_nonneg_right h1 hfac0)

/-- **Lemma P.3(2) (Adaptive-Scale Combinatorial Density Increment — Subset Form).**
Starting from any `U₀ ⊆ Fin n` with `|U₀| ≥ 2` and `d(G[U₀]) ≥ p₀ > 0`, and any `E ≥ 1`,
returns `U ⊆ U₀` with `|U| ≥ 2`, `p' = d(G[U]) ≥ p₀`, `(p')^E |U| ≥ p₀^E |U₀|`
(hence `|U| ≥ p₀^E |U₀|` and `(|U| - 1) p' ≥ p₀^E |U₀| - 1`), and `HasAllScaleCap G U E`. -/
theorem lemma_p3_2_adaptive_density_increment_subset {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U₀ : Finset (Fin n)) (hU₀_ge2 : 2 ≤ U₀.card)
    {p₀ E : ℝ} (hp₀ : 0 < p₀) (hE : 1 ≤ E)
    (hd₀ : p₀ ≤ combDensity G U₀) :
    ∃ U : Finset (Fin n),
      U ⊆ U₀ ∧
      2 ≤ U.card ∧
      p₀ ≤ combDensity G U ∧
      p₀ ^ E * (U₀.card : ℝ) ≤ (combDensity G U) ^ E * (U.card : ℝ) ∧
      p₀ ^ E * (U₀.card : ℝ) ≤ (U.card : ℝ) ∧
      p₀ ^ E * (U₀.card : ℝ) ≤ combDensity G U * (U.card : ℝ) ∧
      p₀ ^ E * (U₀.card : ℝ) - 1 ≤ ((U.card : ℝ) - 1) * combDensity G U ∧
      HasAllScaleCap G U E := by
  classical
  have hE_pos : 0 < E := by linarith
  have hind : ∀ c : ℕ, ∀ V : Finset (Fin n), V.card = c →
      V ⊆ U₀ → 2 ≤ V.card → p₀ ≤ combDensity G V →
      p₀ ^ E * (U₀.card : ℝ) ≤ (combDensity G V) ^ E * (V.card : ℝ) →
      ∃ U : Finset (Fin n),
        U ⊆ U₀ ∧ 2 ≤ U.card ∧ p₀ ≤ combDensity G U ∧
        p₀ ^ E * (U₀.card : ℝ) ≤ (combDensity G U) ^ E * (U.card : ℝ) ∧
        HasAllScaleCap G U E := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro V hc hVU₀ hV2 hpV hpot
      by_cases hac : HasAllScaleCap G V E
      · exact ⟨V, hVU₀, hV2, hpV, hpot, hac⟩
      · unfold HasAllScaleCap at hac
        push Not at hac
        rcases hac with ⟨S, hSV, hS2, hviol⟩
        have hS2r : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
        have hS_den : 0 < (S.card : ℝ) * ((S.card : ℝ) - 1) := by nlinarith
        have hdS_gt : combDensity G V * ((V.card : ℝ) / (S.card : ℝ)) ^ (1 / E) <
            combDensity G S := by
          unfold combDensity; exact (lt_div_iff₀ hS_den).mpr hviol
        have hVpos : (0 : ℝ) < (V.card : ℝ) := by positivity
        have hSpos : (0 : ℝ) < (S.card : ℝ) := by linarith
        have hSV_card : (S.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Finset.card_le_card hSV
        have hrat_ge1 : (1 : ℝ) ≤ (V.card : ℝ) / (S.card : ℝ) := (one_le_div hSpos).mpr hSV_card
        have hrpow_ge1 : (1 : ℝ) ≤ ((V.card : ℝ) / (S.card : ℝ)) ^ (1 / E) :=
          Real.one_le_rpow hrat_ge1 (by positivity)
        have hdV_pos : 0 < combDensity G V := lt_of_lt_of_le hp₀ hpV
        have hdS_gt_dV : combDensity G V < combDensity G S := by nlinarith
        have hS_ne_V : S ≠ V := by
          intro heq; subst heq; linarith
        have hS_ssub : S ⊂ V := Finset.ssubset_iff_subset_ne.mpr ⟨hSV, hS_ne_V⟩
        have hS_lt_c : S.card < c := by rw [← hc]; exact Finset.card_lt_card hS_ssub
        have hpot_step : (combDensity G V) ^ E * (V.card : ℝ) <
            (combDensity G S) ^ E * (S.card : ℝ) := by
          have hlhs_pos : 0 < combDensity G V * ((V.card : ℝ) / (S.card : ℝ)) ^ (1 / E) :=
            mul_pos hdV_pos (Real.rpow_pos_of_pos (div_pos hVpos hSpos) _)
          have hpow := Real.rpow_lt_rpow hlhs_pos.le hdS_gt hE_pos
          rw [Real.mul_rpow hdV_pos.le (Real.rpow_nonneg (div_nonneg hVpos.le hSpos.le) _),
              ← Real.rpow_mul (div_nonneg hVpos.le hSpos.le),
              one_div_mul_cancel hE_pos.ne', Real.rpow_one] at hpow
          have hmul := mul_lt_mul_of_pos_right hpow hSpos
          have hsimp : combDensity G V ^ E * ((V.card : ℝ) / (S.card : ℝ)) * (S.card : ℝ) =
              combDensity G V ^ E * (V.card : ℝ) := by field_simp [hSpos.ne']
          linarith
        exact ih S.card hS_lt_c S rfl (Finset.Subset.trans hSV hVU₀) hS2
          (le_trans hpV hdS_gt_dV.le) (le_trans hpot hpot_step.le)
  have hpot₀ : p₀ ^ E * (U₀.card : ℝ) ≤ (combDensity G U₀) ^ E * (U₀.card : ℝ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp₀.le hd₀ hE_pos.le) (Nat.cast_nonneg _)
  rcases hind U₀.card U₀ rfl (Finset.Subset.refl U₀) hU₀_ge2 hd₀ hpot₀ with
    ⟨U, hUU₀, hU2, hpU, hpotU, hacU⟩
  have hdU_pos : 0 < combDensity G U := lt_of_lt_of_le hp₀ hpU
  have hdU_le1 : combDensity G U ≤ 1 := combDensity_le_one G U hU2
  have hpow_le_d : (combDensity G U) ^ E ≤ combDensity G U := by
    calc (combDensity G U) ^ E ≤ (combDensity G U) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hdU_pos hdU_le1 hE
      _ = combDensity G U := Real.rpow_one _
  have hprod_ge : p₀ ^ E * (U₀.card : ℝ) ≤ combDensity G U * (U.card : ℝ) :=
    le_trans hpotU (mul_le_mul_of_nonneg_right hpow_le_d (Nat.cast_nonneg _))
  have hcard_ge : p₀ ^ E * (U₀.card : ℝ) ≤ (U.card : ℝ) := by
    have : combDensity G U * (U.card : ℝ) ≤ 1 * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_right hdU_le1 (Nat.cast_nonneg _)
    linarith
  have hm1_ge : p₀ ^ E * (U₀.card : ℝ) - 1 ≤ ((U.card : ℝ) - 1) * combDensity G U := by
    have : ((U.card : ℝ) - 1) * combDensity G U = combDensity G U * (U.card : ℝ) - combDensity G U := by
      ring
    linarith
  exact ⟨U, hUU₀, hU2, hpU, hpotU, hcard_ge, hprod_ge, hm1_ge, hacU⟩

/-- **Lemma P.3(2) (Adaptive-Scale Combinatorial Density Increment on `Fin n`).** -/
theorem lemma_p3_2_adaptive_density_increment {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n)
    {p E : ℝ} (hp : 0 < p) (hE : 1 ≤ E)
    (hdG : p ≤ combDensity G Finset.univ) :
    ∃ U : Finset (Fin n),
      2 ≤ U.card ∧
      p ≤ combDensity G U ∧
      p ^ E * (n : ℝ) ≤ (combDensity G U) ^ E * (U.card : ℝ) ∧
      p ^ E * (n : ℝ) ≤ (U.card : ℝ) ∧
      p ^ E * (n : ℝ) ≤ combDensity G U * (U.card : ℝ) ∧
      p ^ E * (n : ℝ) - 1 ≤ ((U.card : ℝ) - 1) * combDensity G U ∧
      HasAllScaleCap G U E := by
  rcases lemma_p3_2_adaptive_density_increment_subset G Finset.univ
      (by simpa using hn) hp hE hdG with
    ⟨U, _, hU2, hpU, hpot, hcard, hprod, hm1, hac⟩
  rw [Finset.card_univ, Fintype.card_fin] at hpot hcard hprod hm1
  exact ⟨U, hU2, hpU, hpot, hcard, hprod, hm1, hac⟩

end AdaptiveDensityIncrement

/-! ## Section 2: Theorem 1(3a) (`G3-4` — Linear Mass `α = ε/24`, `E ≤ 46/ε`, Zero `ln(1/ε)`) -/

section Theorem1_3a_G3_4

/-- Exact `G3-4` density-increment exponent `E_const(ε) = ln(4) / ln(1 + ε/32)`. -/
noncomputable def E_g3_4 (ε : ℝ) : ℝ :=
  Real.log 4 / Real.log (1 + ε / 32)

/-- Explicit `G3-4` Bernoulli cap floor `m_0^{(4)}(ε) = 16 ln(1800 / ε)`. -/
noncomputable def m0_g3_4 (ε : ℝ) : ℝ :=
  16 * Real.log (1800 / ε)

/-- Explicit `G3-4` sparse threshold constant `M_4(ε, β) = 73,760 / (β ε^3)`. -/
noncomputable def M4_g3_4 (ε β : ℝ) : ℝ :=
  73760 / (β * ε ^ 3)

/-- Explicit `G3-4` sparse threshold `n_1^{(4)}(ε, β) = (2 M_4 ln(6 M_4))^{4/β}`. -/
noncomputable def n1_g3_4 (ε β : ℝ) : ℝ :=
  (2 * M4_g3_4 ε β * Real.log (6 * M4_g3_4 ε β)) ^ (4 / β)

/-- Universal exponent bound `E_g3_4(ε) ≤ 46 / ε` for all `ε ∈ (0, 1]`. -/
lemma E_g3_4_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    E_g3_4 ε ≤ 46 / ε := by
  unfold E_g3_4
  have hden_pos : 0 < Real.log (1 + ε / 32) := Real.log_pos (by linarith)
  have hden_ge : ε / 33 ≤ Real.log (1 + ε / 32) := by
    have h1 := div_one_add_le_log_one_add (by positivity : 0 < ε / 32)
    have h2 : ε / 33 ≤ (ε / 32) / (1 + ε / 32) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  rw [div_le_div_iff₀ hden_pos hε0]
  have hlog4 := log_four_lt_46_div_33
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  nlinarith

/-- Lower bound `m0_g3_4 ε > 110` for all `ε ∈ (0, 1]`. -/
lemma m0_g3_4_gt_110 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    110 < m0_g3_4 ε := by
  unfold m0_g3_4
  have h1800 : (1800 : ℝ) ≤ 1800 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hlog_ge : Real.log 1800 ≤ Real.log (1800 / ε) := Real.log_le_log (by norm_num) h1800
  have hlog1800 : (7 : ℝ) < Real.log 1800 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have he7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he7]
    have h1 : Real.exp 1 ^ 7 < (30 / 11 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
    have h2 : (30 / 11 : ℝ) ^ 7 < 1800 := by norm_num
    linarith
  linarith

/-- Analytic Bernoulli tail bound for `G3-4`: `m ≥ m0_g3_4 ε → (m^2/8) exp(-m/8) ≤ ε/96`. -/
lemma g3_4_bernoulli_tail {ε m_r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hm : m0_g3_4 ε ≤ m_r) :
    ((1 / 4 : ℝ) / (1 / 2)) ^ 2 * (m_r ^ 2 / 2) *
      Real.exp (-2 * ((1 / 2 : ℝ) - 1 / 4) ^ 2 * m_r) ≤ ε / 96 := by
  have hm_pos : 0 < m_r := lt_of_lt_of_le (by linarith [m0_g3_4_gt_110 hε0 hε1]) hm
  set t : ℝ := m_r / 16
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_ge : Real.log (1800 / ε) ≤ t := by
    dsimp [t]; unfold m0_g3_4 at hm; linarith
  have hlog_m : Real.log m_r = Real.log 16 + Real.log t := by
    rw [show m_r = 16 * t by dsimp [t]; ring, Real.log_mul (by norm_num) ht_pos.ne']
  have hexp1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hnum : Real.log (12 / ε) < m_r / 8 - 2 * Real.log m_r := by
    have h1 : 2 - 2 * Real.log 2 ≤ t - 2 * Real.log t := sub_two_log_ge ht_pos
    have hconst : Real.log (12 / ε) <
        Real.log (1800 / ε) + (2 - 2 * Real.log 2) - 2 * Real.log 16 := by
      have hlog12 : Real.log (12 / ε) = Real.log 12 - Real.log ε :=
        Real.log_div (by norm_num) hε0.ne'
      have hlog1800 : Real.log (1800 / ε) = Real.log 1800 - Real.log ε :=
        Real.log_div (by norm_num) hε0.ne'
      rw [hlog12, hlog1800]
      -- Equivalent to log(12 * 4 * 256) < log(1800) + 2, i.e., 12288 < 1800 * e^2
      have hgoal : Real.log 12 + 2 * Real.log 2 + 2 * Real.log 16 < Real.log 1800 + 2 := by
        rw [← Real.exp_lt_exp]
        rw [Real.exp_add, Real.exp_add, Real.exp_add,
            Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        have h2 : Real.exp (2 * Real.log 2) = 4 := by
          rw [show (2 : ℝ) * Real.log 2 = (2 : ℕ) * Real.log 2 by norm_num,
              Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
        have h16 : Real.exp (2 * Real.log 16) = 256 := by
          rw [show (2 : ℝ) * Real.log 16 = (2 : ℕ) * Real.log 16 by norm_num,
              Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
        have he2 : (271 / 100 : ℝ) ^ 2 < Real.exp 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
        rw [h2, h16]
        nlinarith
      linarith
    have hsplit : m_r / 8 - 2 * Real.log m_r = t + (t - 2 * Real.log t) - 2 * Real.log 16 := by
      rw [hlog_m]; dsimp [t]; ring
    linarith
  have h1 : m_r ^ 2 * Real.exp (-(m_r / 8)) < ε / 12 := by
    have hneg : 2 * Real.log m_r - m_r / 8 < Real.log (ε / 12) := by
      have hinv : Real.log (ε / 12) = -Real.log (12 / ε) := by
        rw [← Real.log_inv, inv_div]
      linarith
    have hexp := Real.exp_lt_exp.mpr hneg
    rw [Real.exp_log (by positivity), Real.exp_sub,
        show (2 : ℝ) * Real.log m_r = (2 : ℕ) * Real.log m_r by norm_num,
        Real.exp_nat_mul, Real.exp_log hm_pos, div_eq_mul_inv, ← Real.exp_neg] at hexp
    exact hexp
  have hsimp : ((1 / 4 : ℝ) / (1 / 2)) ^ 2 * (m_r ^ 2 / 2) *
      Real.exp (-2 * ((1 / 2 : ℝ) - 1 / 4) ^ 2 * m_r) =
      (1 / 8 : ℝ) * (m_r ^ 2 * Real.exp (-(m_r / 8))) := by
    rw [show (-2 : ℝ) * ((1 / 2 : ℝ) - 1 / 4) ^ 2 * m_r = -(m_r / 8) by ring]
    ring
  rw [hsimp]; linarith

/-- Helper for `G3-4` shifted-density floor on `η ≤ 5/24`. -/
lemma g3_4_floor_numeric {ε κ η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hκ0 : 0 ≤ κ) (hκ_le : κ ≤ 1 / 960) (hη0 : 0 ≤ η) (hη_le : η ≤ 5 / 24) :
    (0.762 : ℝ) <
      1 - 2 * (η / (1 - η)) ^ 2 - (ε / 24) * ((1 + η) / (1 - η)) ^ 2 - κ / (1 - η) := by
  have hmono := lemma2_1_closed_form_anti (ε_tilde := ε / 24) (κ := κ)
    (by positivity) hκ0 hη0 hη_le (by norm_num)
  have hε24 : ε / 24 ≤ 1 / 24 := by linarith
  have hsq : 0 ≤ ((1 + (5 / 24 : ℝ)) / (1 - 5 / 24)) ^ 2 := by positivity
  have hε_term : (ε / 24) * ((1 + (5 / 24 : ℝ)) / (1 - 5 / 24)) ^ 2 ≤
      (1 / 24 : ℝ) * ((1 + 5 / 24) / (1 - 5 / 24)) ^ 2 :=
    mul_le_mul_of_nonneg_right hε24 hsq
  have hdiv_κ : κ / (1 - 5 / 24) ≤ (1 / 960 : ℝ) / (1 - 5 / 24) :=
    div_le_div_of_nonneg_right hκ_le (by norm_num)
  have hnum : (0.762 : ℝ) <
      1 - 2 * ((5 / 24 : ℝ) / (1 - 5 / 24)) ^ 2 -
      (1 / 24 : ℝ) * ((1 + 5 / 24) / (1 - 5 / 24)) ^ 2 - (1 / 960 : ℝ) / (1 - 5 / 24) := by
    norm_num
  linarith only [hmono, hε_term, hdiv_κ, hnum]

/-- Helper: decoupled-budget core extraction for `G3-4` on the density-incremented subgraph `G'`. -/
lemma g3_4_core_extract {m n : ℕ} (hm_ge2 : 2 ≤ m) (hmn : m ≤ n)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {ε Λ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hspec' : CenteredSpectralCap (adjMat G') Λ)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hm_ge_m0 : m0_g3_4 ε ≤ (m : ℝ))
    (hdisc' : ∀ S : Finset (Fin m),
      (1 / 4 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + ε / 32) * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)))
    (hΛ' : Λ ≤ (1 / 20 : ℝ) * ε * (1 / 2) * (ε / 24) * (((m : ℝ) - 1) * combDensity G' Finset.univ))
    (hround' : Real.log (2 * (n : ℝ) + 1) ≤
      (ε ^ 2 / 192) * (1 / 2) * (ε / 24) * (((m : ℝ) - 1) * combDensity G' Finset.univ)) :
    ∃ R' : Finset (Fin m),
      IsNearlyRegular G' R' (1 + ε) ∧
      HasPosMinDeg G' R' ∧
      (1 / 28 : ℝ) * ε * (m : ℝ) < (R'.card : ℝ) := by
  set α : ℝ := ε / 24
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < 1 / 2 := by dsimp [α]; linarith
  have hbudget : (1 / 6 : ℝ) + 2 * α < 1 := by dsimp [α]; linarith
  have hfloor : ∀ S : Finset (Fin m),
      1 - (S.card : ℝ) / (m : ℝ) ≤ 1 / 6 + α →
      HasFractionalCap (adjMat G') (1 / 2)
        ((1 + ε / 32 + ε / 96) * quadDensity G' Finset.univ) →
      (0.762 : ℝ) * quadDensity G' Finset.univ < shiftedDensity (adjMat G') Λ S := by
    intro S hη_le hcap
    have hm_pos : 0 < m := by omega
    have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
    have hη_le_524 : 1 - (S.card : ℝ) / (m : ℝ) ≤ 5 / 24 := by dsimp [α] at hη_le; linarith
    have hS_pos : 0 < S.card := by
      have hdiv : (19 / 24 : ℝ) ≤ (S.card : ℝ) / (m : ℝ) := by linarith
      have : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) ((le_div_iff₀ hm_r).mp hdiv)
      exact_mod_cast this
    set ρ' : ℝ := quadDensity G' Finset.univ
    have hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, adjMat G' i j) / ((m : ℝ) ^ 2) := by
      dsimp [ρ', quadDensity]; rw [Fintype.card_fin, doubleEdgeCount_cast_eq_sum_adjMat]
    have hmρ'_eq : (m : ℝ) * ρ' = ((m : ℝ) - 1) * combDensity G' Finset.univ := by
      dsimp [ρ']
      have h := quadDensity_eq_combDensity G' Finset.univ (by simpa using hm_ge2)
      rw [Finset.card_univ, Fintype.card_fin] at h; rw [h]; field_simp
    have hρ'_pos : 0 < ρ' := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      have : 0 < (m : ℝ) * ρ' := by rw [hmρ'_eq]; nlinarith
      nlinarith
    have hcap' : HasFractionalCap (adjMat G') (1 / 2) ((1 + ε / 24) * ρ') := by
      have heq : 1 + ε / 24 = 1 + ε / 32 + ε / 96 := by ring
      rw [heq]; exact hcap
    have hbw2 := lemma2_1_unconditional_closed_form hm_pos (adjMat G') (adjMat_symm G')
      (adjMat_nonneg G') Λ (1 / 2) (ε / 24) hspec'.1 (by positivity) (by norm_num)
      ρ' hρ'_def hρ'_pos hcap' S hS_pos (by linarith)
    set η : ℝ := 1 - (S.card : ℝ) / (m : ℝ)
    set κ : ℝ := Λ / ((m : ℝ) * ρ')
    have hη0 : 0 ≤ η := by
      have hle : (S.card : ℝ) ≤ (m : ℝ) := by
        have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
      dsimp [η]; linarith [(div_le_one hm_r).mpr hle]
    have hκ0 : 0 ≤ κ := div_nonneg hspec'.1 (mul_pos hm_r hρ'_pos).le
    have hκ_le : κ ≤ 1 / 960 := by
      dsimp [κ]; rw [hmρ'_eq, div_le_iff₀ (by rw [← hmρ'_eq]; positivity)]
      have h1 : ε ^ 2 / 960 ≤ 1 / 960 := by
        have hsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
        linarith only [hsq]
      have h2 : Λ ≤ (ε ^ 2 / 960) * (((m : ℝ) - 1) * combDensity G' Finset.univ) := by
        have hEq : (1 / 20 : ℝ) * ε * (1 / 2) * (ε / 24) = ε ^ 2 / 960 := by ring
        rw [hEq] at hΛ'; exact hΛ'
      have hpos : 0 ≤ ((m : ℝ) - 1) * combDensity G' Finset.univ := by
        rw [← hmρ'_eq]; positivity
      exact le_trans h2 (mul_le_mul_of_nonneg_right h1 hpos)
    have hfl := g3_4_floor_numeric hε0 hε1 hκ0 hκ_le hη0 hη_le_524
    have hgt : (0.762 : ℝ) < shiftedDensity (adjMat G') Λ S / ρ' := by
      dsimp only [η, κ] at hfl; linarith only [hbw2, hfl]
    exact (lt_div_iff₀ hρ'_pos).mp hgt
  have hcontra : (1 + ((1 / 2 : ℝ) * (1 - α) / (α * (1 - 1 / 2))) * (ε / 32 + ε / 96)) *
      Real.exp (-(ε / 2) * (1 / 6) / α) ≤ 0.762 := by
    have hpref : 1 + ((1 / 2 : ℝ) * (1 - α) / (α * (1 - 1 / 2))) * (ε / 32 + ε / 96) =
        2 - ε / 24 := by dsimp [α]; field_simp; ring
    have hexp_arg : -(ε / 2) * (1 / 6) / α = -2 := by dsimp [α]; field_simp; ring
    rw [hpref, hexp_arg]
    have hexp2 : (27 / 10 : ℝ) ^ 2 < Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    have hneg2 : Real.exp (-2) < 1 / (27 / 10 : ℝ) ^ 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hexp2
    have hbound : (2 : ℝ) * Real.exp (-2) < 0.762 := by nlinarith
    nlinarith [Real.exp_pos (-2 : ℝ)]
  rcases core_extract_decoupled hm_ge2 hmn G' hε0 hε1 hspec' hp'_pos
      (by norm_num) (by norm_num) (by norm_num) (by positivity) hdisc'
      (g3_4_bernoulli_tail hε0 hε1 hm_ge_m0) hα_pos hα_lt (by norm_num) hbudget
      (by norm_num) (by norm_num) (by rw [le_div_iff₀ (by linarith)]; linarith)
      hfloor hcontra hΛ' hround' with
    ⟨R', hR'_reg, hR'_pos, hR'_card⟩
  refine ⟨R', hR'_reg, hR'_pos, ?_⟩
  have h78 : (7 / 8 : ℝ) ≤ 1 - ε / 8 := by linarith
  have hcoeff : (1 / 28 : ℝ) * ε < (7 / 8) * α := by dsimp [α]; linarith
  have hm_pos : 0 < (m : ℝ) := by positivity
  have h1 : (1 / 28 : ℝ) * ε * (m : ℝ) < (1 - ε / 8) * α * (m : ℝ) := by
    nlinarith [mul_lt_mul_of_pos_right hcoeff hm_pos,
               mul_le_mul_of_nonneg_right h78 (mul_pos hα_pos hm_pos).le]
  linarith

/-- **Theorem 1(3a) (`G3-4` Dense Non-Asymptotic — Linear Mass `α = ε/24`, Zero `ln(1/ε)`).**
For every `ε ∈ (0, 1]`, `d(G) ≥ p > 0`, `m_lb = p^{E_const(ε)} n ≥ m_0^{(4)}(ε)`,
`Λ ≤ (ε^2 / 960) (m_lb - 1)`, and `m_lb - 1 ≥ (9220 / ε^3) ln(2 n + 1)`:
`f^+(G, 1 + ε) > (1/28) ε p^{E_const(ε)} n ≥ (1/28) ε p^{46/ε} n`. -/
theorem theorem_g3_4_dense_nonasymptotic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {ε p Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p)
    (hspec : CenteredSpectralCap (adjMat G) Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm0 : m0_g3_4 ε ≤ p ^ E_g3_4 ε * (n : ℝ))
    (hΛ : Λ ≤ (ε ^ 2 / 960) * (p ^ E_g3_4 ε * (n : ℝ) - 1))
    (hround : (9220 / ε ^ 3) * Real.log (2 * (n : ℝ) + 1) ≤ p ^ E_g3_4 ε * (n : ℝ) - 1) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      (1 / 28 : ℝ) * ε * p ^ E_g3_4 ε * (n : ℝ) < (R.card : ℝ) ∧
      (1 / 28 : ℝ) * ε * p ^ (46 / ε) * (n : ℝ) ≤ (1 / 28 : ℝ) * ε * p ^ E_g3_4 ε * (n : ℝ) := by
  have hexp_eq : Real.log (1 / (1 / 4 : ℝ)) / Real.log (1 + ε / 32) = E_g3_4 ε := by
    unfold E_g3_4; norm_num
  have hmlb_2g : 2 / (1 / 4 : ℝ) ≤
      p ^ (Real.log (1 / (1 / 4 : ℝ)) / Real.log (1 + ε / 32)) * (n : ℝ) := by
    rw [hexp_eq]; linarith [m0_g3_4_gt_110 hε0 hε1, hm0]
  rcases lemma3_1_density_increment G hn hp0 (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1) (by positivity : 0 < ε / 32)
      (by nlinarith : (1 + ε / 32) * (1 / 4) < 1) hdG hmlb_2g with
    ⟨k, ch, _, _, _, _, hinv, hdiscU⟩
  let U : Finset (Fin n) := ch ⟨k, Nat.lt_succ_self k⟩
  have hU_inv := hinv ⟨k, Nat.lt_succ_self k⟩
  rw [hexp_eq] at hU_inv
  have hU_ge2 : 2 ≤ U.card := hU_inv.1
  have hm_ge_mlb : p ^ E_g3_4 ε * (n : ℝ) ≤ (U.card : ℝ) := hU_inv.2.2.1
  have hm_ge_m0 : m0_g3_4 ε ≤ (U.card : ℝ) := le_trans hm0 hm_ge_mlb
  have hpU_pos : 0 < combDensity G U := lt_of_lt_of_le (by positivity) hU_inv.2.2.2.1
  have hprod_m1 : p ^ E_g3_4 ε * (n : ℝ) - 1 ≤ ((U.card : ℝ) - 1) * combDensity G U :=
    hU_inv.2.2.2.2.2
  have hU_le_n : U.card ≤ n := by
    have := Finset.card_le_univ U; rwa [Fintype.card_fin] at this
  let G' := inducedFinGraph G U
  have hspec' : CenteredSpectralCap (adjMat G') Λ := lemma1_1_graph_interlacing G Λ hspec U
  have hp'_eq : combDensity G' Finset.univ = combDensity G U := combDensity_inducedFinGraph G U
  have hdisc' : ∀ S : Finset (Fin U.card),
      (1 / 4 : ℝ) * (U.card : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + ε / 32) * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    intro S hS_size
    let S' := liftSubset U S
    have hS'_sub : S' ⊆ U := liftSubset_subset U S
    have hS'_card : S'.card = S.card := liftSubset_card U S
    rw [doubleEdgeCount_liftSubset G U S, hp'_eq, ← hS'_card]
    exact hdiscU S' hS'_sub (by rwa [hS'_card])
  have hΛ' : Λ ≤ (1 / 20 : ℝ) * ε * (1 / 2) * (ε / 24) * (((U.card : ℝ) - 1) * combDensity G' Finset.univ) := by
    rw [hp'_eq]
    have hcoeff : (1 / 20 : ℝ) * ε * (1 / 2) * (ε / 24) = ε ^ 2 / 960 := by ring
    rw [hcoeff]
    exact le_trans hΛ (mul_le_mul_of_nonneg_left hprod_m1 (by positivity))
  have hround' : Real.log (2 * (n : ℝ) + 1) ≤
      (ε ^ 2 / 192) * (1 / 2) * (ε / 24) * (((U.card : ℝ) - 1) * combDensity G' Finset.univ) := by
    rw [hp'_eq]
    have hprod : (9220 / ε ^ 3) * Real.log (2 * (n : ℝ) + 1) ≤
        ((U.card : ℝ) - 1) * combDensity G U := le_trans hround hprod_m1
    have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ ε ^ 3 / 9220)
    have hcancel : ε ^ 3 / 9220 * (9220 / ε ^ 3 * Real.log (2 * (n : ℝ) + 1)) =
        Real.log (2 * (n : ℝ) + 1) := by field_simp
    have hle : ε ^ 3 / 9220 ≤ (ε ^ 2 / 192) * (1 / 2) * (ε / 24) := by
      have : (ε ^ 2 / 192) * (1 / 2) * (ε / 24) = ε ^ 3 / 9216 := by ring
      rw [this]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    have hU1_pos : 0 ≤ ((U.card : ℝ) - 1) * combDensity G U := by
      have : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU_ge2
      exact mul_nonneg (by linarith) hpU_pos.le
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_right hle hU1_pos)
  rcases g3_4_core_extract hU_ge2 hU_le_n G' hε0 hε1 hspec' (by rwa [hp'_eq]) hm_ge_m0
      hdisc' hΛ' hround' with ⟨R', hR'_reg, hR'_pos, hR'_card⟩
  refine ⟨liftSubset U R', isNearlyRegular_liftSubset G U R' (1 + ε) hR'_reg,
    hasPosMinDeg_liftSubset G U R' hR'_pos, ?_, ?_⟩
  · rw [liftSubset_card]
    have hmul := mul_le_mul_of_nonneg_left hm_ge_mlb (by positivity : 0 ≤ (1 / 28 : ℝ) * ε)
    linarith
  · have hp1 : p ≤ 1 := le_trans hdG (combDensity_le_one G Finset.univ (by simpa using hn))
    have hpow := Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (E_g3_4_le hε0 hε1)
    have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (1 / 28 : ℝ) * ε * (n : ℝ))
    linarith

/-- Helper: pure real numeric inequalities for `theorem_g3_4_sparse_unconditional`. -/
lemma g3_4_sparse_numeric {n : ℕ} {ε β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hn1 : n1_g3_4 ε β ≤ (n : ℝ)) :
    let a : ℝ := 3 * β * ε / 184
    let a' : ℝ := β * ε / 69
    let p_0 : ℝ := (n : ℝ) ^ (-a)
    2 ≤ n ∧
    (0 : ℝ) < p_0 ∧
    (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ∧
    m0_g3_4 ε ≤ p_0 ^ E_g3_4 ε * (n : ℝ) ∧
    (n : ℝ) ^ (1 - β) ≤ (ε ^ 2 / 960) * (p_0 ^ E_g3_4 ε * (n : ℝ) - 1) ∧
    (9220 / ε ^ 3) * Real.log (2 * (n : ℝ) + 1) ≤ p_0 ^ E_g3_4 ε * (n : ℝ) - 1 ∧
    (n : ℝ) ^ a' ≤ (1 / 28 : ℝ) * ε * p_0 ^ (46 / ε) * (n : ℝ) := by
  intro a a' p_0
  set M4 : ℝ := M4_g3_4 ε β
  have hε3_le1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hβε3_le1 : β * ε ^ 3 ≤ 1 := mul_le_one₀ hβ1 (by positivity) hε3_le1
  have hM4_ge : (73760 : ℝ) ≤ M4 := by
    dsimp [M4, M4_g3_4]; rw [le_div_iff₀ (by positivity)]; linarith
  have hM4_pos : 0 < M4 := by linarith
  have hlog6M4_ge : (12 : ℝ) < Real.log (6 * M4) := by
    have h1 : (6 * 73760 : ℝ) ≤ 6 * M4 := by linarith
    have h2 := Real.log_le_log (by norm_num) h1
    have h3 : (12 : ℝ) < Real.log (6 * 73760 : ℝ) := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have he12 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he12]
      have ha : Real.exp 1 ^ 12 < (30 / 11 : ℝ) ^ 12 :=
        pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
      have hb : (30 / 11 : ℝ) ^ 12 < 6 * 73760 := by norm_num
      linarith
    linarith
  set x0 : ℝ := 2 * M4 * Real.log (6 * M4)
  have hx0_pos : 0 < x0 := by dsimp [x0]; positivity
  set x : ℝ := (n : ℝ) ^ (β / 4)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0_pos _) hn1
  have hx_ge : x0 ≤ x := by
    dsimp [x]
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0_pos _).le hn1 (by positivity : 0 ≤ β / 4)
    rw [← Real.rpow_mul hx0_pos.le, show 4 / β * (β / 4) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have hx_ge_24M4 : 24 * M4 ≤ x := by dsimp [x0] at hx_ge; nlinarith
  have hx_ge_1e6 : (1770000 : ℝ) / (β * ε ^ 3) ≤ x := by
    dsimp [M4, M4_g3_4] at hx_ge_24M4
    have : 24 * (73760 / (β * ε ^ 3)) = 1770240 / (β * ε ^ 3) := by ring
    have : (1770000 : ℝ) / (β * ε ^ 3) ≤ 1770240 / (β * ε ^ 3) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hx_gt_1e6 : (1770000 : ℝ) < x := by
    have : (1770000 : ℝ) ≤ 1770000 / (β * ε ^ 3) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hx_le_n : x ≤ (n : ℝ) := by
    have hng1 : (1 : ℝ) < (n : ℝ) := by
      by_contra hle; push Not at hle
      linarith [Real.rpow_le_one hn_pos.le hle (by positivity : 0 ≤ β / 4)]
    calc x = (n : ℝ) ^ (β / 4) := rfl
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hng1.le (by linarith)
      _ = (n : ℝ) := Real.rpow_one _
  have hn_gt_1e6 : (1770000 : ℝ) < (n : ℝ) := by linarith
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (n : ℝ))
  have hlog_n : Real.log (n : ℝ) = (4 / β) * Real.log x := by
    dsimp [x]; rw [Real.log_rpow hn_pos]; field_simp
  have hp0_pos : 0 < p_0 := Real.rpow_pos_of_pos hn_pos _
  have hna'_le : (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) := by
    have hcase1 : 1 + (n : ℝ) ^ (-(1 - a)) ≤ (n : ℝ) ^ (a - a') := by
      have hlin : 1 + (a - a') * Real.log (n : ℝ) ≤ (n : ℝ) ^ (a - a') := by
        rw [Real.rpow_def_of_pos hn_pos]
        have h1 := Real.add_one_le_exp (Real.log (n : ℝ) * (a - a'))
        have h2 : Real.log (n : ℝ) * (a - a') = (a - a') * Real.log (n : ℝ) := mul_comm _ _
        linarith only [h1, h2]
      have ha_diff : a - a' = β * ε / 552 := by dsimp [a, a']; ring
      have h1a : (1 / 4 : ℝ) ≤ 1 - a := by
        have hβε : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1
        dsimp [a]; linarith only [hβε]
      have hlogx_ge : (1 : ℝ) < Real.log x := by
        have hlt : Real.exp 1 < x := by linarith only [exp_one_lt_30_div_11, hx_gt_1e6]
        have h := Real.log_lt_log (Real.exp_pos 1) hlt; rwa [Real.log_exp] at h
      have hn1a_ge : x ≤ (n : ℝ) ^ (1 - a) := by
        calc x = (n : ℝ) ^ (β / 4) := rfl
          _ ≤ (n : ℝ) ^ (1 - a) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hprod_gt1 : 1 < (n : ℝ) ^ (1 - a) * ((a - a') * Real.log (n : ℝ)) := by
        rw [ha_diff, hlog_n]
        have hsimp : β * ε / 552 * (4 / β * Real.log x) = ε / 138 * Real.log x := by field_simp; ring
        rw [hsimp]
        have hxε : 1770000 ≤ x * ε := by
          have h1 : 1770000 / ε ≤ 1770000 / (β * ε ^ 3) := by
            rw [div_le_div_iff₀ hε0 (by positivity)]
            have : β * ε ^ 2 ≤ 1 := mul_le_one₀ hβ1 (sq_nonneg _) (pow_le_one₀ hε0.le hε1)
            nlinarith
          exact (div_le_iff₀ hε0).mp (le_trans h1 hx_ge_1e6)
        have hmul1 : 1770000 / 138 ≤ x * (ε / 138) := by linarith only [hxε]
        have hmul2 : x * (ε / 138) ≤ (n : ℝ) ^ (1 - a) * (ε / 138 * Real.log x) := by
          have hstep1 : x * (ε / 138) ≤ x * (ε / 138 * Real.log x) := by
            have hεlog : ε / 138 ≤ ε / 138 * Real.log x := by
              have := mul_le_mul_of_nonneg_left hlogx_ge.le (by positivity : 0 ≤ ε / 138)
              linarith only [this]
            exact mul_le_mul_of_nonneg_left hεlog (by linarith only [hx_gt_1e6])
          exact le_trans hstep1 (mul_le_mul_of_nonneg_right hn1a_ge (by positivity))
        linarith only [hmul1, hmul2]
      have hinv : (n : ℝ) ^ (-(1 - a)) < (a - a') * Real.log (n : ℝ) := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div, div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        linarith only [hprod_gt1]
      linarith only [hlin, hinv]
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hcase1 (Real.rpow_pos_of_pos hn_pos (1 - a + a')).le
    have hlhs : (1 + (n : ℝ) ^ (-(1 - a))) * (n : ℝ) ^ (1 - a + a') =
        (n : ℝ) ^ a' * ((n : ℝ) ^ (1 - a) + 1) := by
      rw [add_mul, one_mul, ← Real.rpow_add hn_pos]
      rw [show -(1 - a) + (1 - a + a') = a' by ring,
          show (n : ℝ) ^ (1 - a + a') = (n : ℝ) ^ a' * (n : ℝ) ^ (1 - a) by
            rw [← Real.rpow_add hn_pos]; congr 1; ring]
      ring
    have hrhs : (n : ℝ) ^ (a - a') * (n : ℝ) ^ (1 - a + a') = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, show a - a' + (1 - a + a') = 1 by ring, Real.rpow_one]
    linarith only [hmul, hlhs, hrhs]
  have hp0_le1 : p_0 ≤ 1 := by
    dsimp [p_0]; rw [Real.rpow_neg hn_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by dsimp [a]; positivity))
  have hmlb_46 : p_0 ^ (46 / ε) * (n : ℝ) = (n : ℝ) ^ (1 - 3 / 4 * β) := by
    dsimp [p_0]; rw [← Real.rpow_mul hn_pos.le]
    have hexp : -a * (46 / ε) = -(3 / 4 * β) := by dsimp [a]; field_simp; ring
    rw [hexp]
    conv_lhs => rw [show (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) =
      (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hmlb_ge_46 : (n : ℝ) ^ (1 - 3 / 4 * β) ≤ p_0 ^ E_g3_4 ε * (n : ℝ) := by
    rw [← hmlb_46]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hp0_pos hp0_le1 (E_g3_4_le hε0 hε1)) hn_pos.le
  have hmlb_ge_x : x ≤ p_0 ^ E_g3_4 ε * (n : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hmlb_ge_46
  have hm0_le : m0_g3_4 ε ≤ p_0 ^ E_g3_4 ε * (n : ℝ) := by
    have hlog_le : Real.log (1800 / ε) ≤ 1800 / ε := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1800 / ε)]
    have hm0_ub : m0_g3_4 ε ≤ 28800 / ε := by
      unfold m0_g3_4
      have h16 : 16 * (1800 / ε) = 28800 / ε := by ring
      linarith only [hlog_le, h16]
    have h28800 : 28800 / ε ≤ 1770000 / (β * ε ^ 3) := by
      rw [div_le_div_iff₀ hε0 (by positivity)]
      have : β * ε ^ 2 ≤ 1 := mul_le_one₀ hβ1 (sq_nonneg _) (pow_le_one₀ hε0.le hε1)
      nlinarith
    linarith only [hm0_ub, h28800, hx_ge_1e6, hmlb_ge_x]
  have hmlb_m1 : x / 2 ≤ p_0 ^ E_g3_4 ε * (n : ℝ) - 1 := by linarith only [hmlb_ge_x, hx_gt_1e6]
  have hΛ_ok : (n : ℝ) ^ (1 - β) ≤ (ε ^ 2 / 960) * (p_0 ^ E_g3_4 ε * (n : ℝ) - 1) := by
    have h1 : (n : ℝ) ^ (1 - β) * x = (n : ℝ) ^ (1 - 3 / 4 * β) := by
      dsimp [x]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h2 : (n : ℝ) ^ (1 - β) ≤ (p_0 ^ E_g3_4 ε * (n : ℝ)) / x := by
      rw [le_div_iff₀ (by linarith only [hx_gt_1e6])]; linarith only [h1, hmlb_ge_46]
    have h3 : (p_0 ^ E_g3_4 ε * (n : ℝ)) / x ≤ (2 / x) * (p_0 ^ E_g3_4 ε * (n : ℝ) - 1) := by
      rw [div_eq_mul_inv, show 2 / x * (p_0 ^ E_g3_4 ε * (n : ℝ) - 1) =
        (2 * (p_0 ^ E_g3_4 ε * (n : ℝ) - 1)) * x⁻¹ by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hmlb_ge_x, hx_gt_1e6])
        (inv_nonneg.mpr (by linarith only [hx_gt_1e6]))
    have h2x : 2 / x ≤ ε ^ 2 / 960 := by
      rw [div_le_div_iff₀ (by linarith only [hx_gt_1e6]) (by norm_num)]
      have h1770 : 1770000 / ε ^ 2 ≤ x := by
        have h1 : 1770000 / ε ^ 2 ≤ 1770000 / (β * ε ^ 3) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hε0) (by positivity)]
          have : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1
          nlinarith
        linarith only [h1, hx_ge_1e6]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hε0)).mp h1770
      linarith only [hmul]
    exact le_trans h2 (le_trans h3 (mul_le_mul_of_nonneg_right h2x (by linarith only [hmlb_m1, hx_gt_1e6])))
  have hround_ok : (9220 / ε ^ 3) * Real.log (2 * (n : ℝ) + 1) ≤
      p_0 ^ E_g3_4 ε * (n : ℝ) - 1 := by
    have hinv := claim_x_div_log_3x (by linarith only [hM4_ge] : 1 ≤ M4) hx_ge
    have hM4_log : M4 * Real.log (3 * x) < x := (lt_div_iff₀ (Real.log_pos (by linarith only [hx_gt_1e6]))).mp hinv
    have hlog_2n : Real.log (2 * (n : ℝ) + 1) < (4 / β) * Real.log (3 * x) := by
      have hlt1 : Real.log (2 * (n : ℝ) + 1) < Real.log (3 * (n : ℝ)) :=
        Real.log_lt_log (by linarith only [hn_gt_1e6]) (by linarith only [hn_gt_1e6])
      have hmul3 : Real.log (3 * (n : ℝ)) = Real.log 3 + Real.log (n : ℝ) :=
        Real.log_mul (by norm_num) hn_pos.ne'
      have hmul3x : Real.log (3 * x) = Real.log 3 + Real.log x :=
        Real.log_mul (by norm_num) (by linarith only [hx_gt_1e6])
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h4b : (1 : ℝ) < 4 / β := by rw [one_lt_div hβ0]; linarith only [hβ1]
      have h3_lt : Real.log 3 + (4 / β) * Real.log x < (4 / β) * (Real.log 3 + Real.log x) := by
        have := mul_lt_mul_of_pos_right h4b hlog3_pos; linarith only [this]
      rw [hmul3, hlog_n] at hlt1; rw [hmul3x]; linarith only [hlt1, h3_lt]
    have heq : (9220 / ε ^ 3) * ((4 / β) * Real.log (3 * x)) = (M4 / 2) * Real.log (3 * x) := by
      dsimp [M4, M4_g3_4]; field_simp; ring
    have h1 : (9220 / ε ^ 3) * Real.log (2 * (n : ℝ) + 1) < (M4 / 2) * Real.log (3 * x) := by
      rw [← heq]; exact mul_lt_mul_of_pos_left hlog_2n (by positivity)
    linarith only [h1, hM4_log, hmlb_m1]
  have hbeat : (n : ℝ) ^ a' ≤ (1 / 28 : ℝ) * ε * p_0 ^ (46 / ε) * (n : ℝ) := by
    rw [mul_assoc ((1 / 28 : ℝ) * ε), hmlb_46]
    have ha'_le : a' ≤ 1 / 69 := by
      dsimp [a']; have h1 : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1; linarith only [h1]
    have hexp_ge : (1 / 8 : ℝ) ≤ 1 - 3 / 4 * β - a' := by linarith only [hβ1, ha'_le]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn_gt_1e6]
    have hx_le_n14 : x ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1])
    have hsq_x : Real.sqrt x ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := by
      calc Real.sqrt x ≤ Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt hx_le_n14
        _ = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        _ = (n : ℝ) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge
    have h28_le : 28 / ε ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) (by linarith only [hx_gt_1e6])]
      have h1770 : (28 / ε) ^ 2 ≤ 1770000 / (β * ε ^ 3) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hε0) (by positivity)]
        have hβε : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1
        have h1 : (28 : ℝ) ^ 2 * (β * ε ^ 3) = 784 * (β * ε) * ε ^ 2 := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_right (by linarith only [hβε]) (sq_nonneg ε)
      linarith only [h1770, hx_ge_1e6]
    have hmul := mul_le_mul_of_nonneg_right (le_trans h28_le hsq_x) (Real.rpow_pos_of_pos hn_pos a').le
    rw [← Real.rpow_add hn_pos, show 1 - 3 / 4 * β - a' + a' = 1 - 3 / 4 * β by ring] at hmul
    have h28_mul := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (1 / 28 : ℝ) * ε)
    have hlhs : (1 / 28 : ℝ) * ε * (28 / ε * (n : ℝ) ^ a') = (n : ℝ) ^ a' := by field_simp
    linarith only [h28_mul, hlhs]
  exact ⟨hn2, hp0_pos, hna'_le, hm0_le, hΛ_ok, hround_ok, hbeat⟩

/-- **Theorem 1(3a) (`G3-4` Sparse Unconditional Bound — Zero `ln(1/ε)`).**
For all `ε, β ∈ (0, 1]` and `n ≥ n_1^{(4)}(ε, β)`, every graph obeying `λ_max(PAP) ≤ n^{1-β}`
has a `(1 + ε)`-nearly regular induced subgraph of order `≥ n^{β ε / 69}`. -/
theorem theorem_g3_4_sparse_unconditional {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_g3_4 ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (β * ε / 69) ≤ (R.card : ℝ) := by
  rcases g3_4_sparse_numeric hε0 hε1 hβ0 hβ1 hn1 with
    ⟨hn2, hp0_pos, hna'_le, hm0_le, hΛ_ok, hround_ok, hbeat⟩
  set a : ℝ := 3 * β * ε / 184
  set p_0 : ℝ := (n : ℝ) ^ (-a)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hsparse : combDensity G Finset.univ < p_0
  · rcases turan_indep_set G hn2 with ⟨I, hI_ind, hI_turan⟩
    have hd0 := combDensity_nonneg G Finset.univ (by simpa using hn2)
    have hden_pos : 0 < ((n : ℝ) - 1) * combDensity G Finset.univ + 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hden_lt : ((n : ℝ) - 1) * combDensity G Finset.univ + 1 < (n : ℝ) ^ (1 - a) + 1 := by
      have h1 : ((n : ℝ) - 1) * combDensity G Finset.univ < (n : ℝ) * p_0 := by
        nlinarith [mul_lt_mul_of_pos_left hsparse hn_pos]
      have h2 : (n : ℝ) * p_0 = (n : ℝ) ^ (1 - a) := by
        dsimp [p_0]; rw [show 1 - a = 1 + (-a) by ring, Real.rpow_add hn_pos, Real.rpow_one]
      linarith
    have hturan_gt : (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ≤ (I.card : ℝ) :=
      le_trans (div_le_div_of_nonneg_left hn_pos.le hden_pos hden_lt.le) hI_turan
    exact ⟨I, isNearlyRegular_of_isIndepSet G I (1 + ε) hI_ind, le_trans hna'_le hturan_gt⟩
  · push Not at hsparse
    rcases theorem_g3_4_dense_nonasymptotic G hn2 hε0 hε1 hp0_pos hspec hsparse
        hm0_le hΛ_ok hround_ok with ⟨R, hR_reg, _, hR_card, hR_46⟩
    exact ⟨R, hR_reg, by linarith only [hR_card, hR_46, hbeat]⟩

end Theorem1_3a_G3_4

/-! ## Section 3: Theorem 1(3b) (`G3-5` — Adaptive Pure-`O(1/ε)` Core & Corollaries) -/

section Theorem1_3b_G3_5

/-- Shorthand `L(ε) := 1 + ln(1 / ε) = ln(e / ε) ≥ 1`. -/
noncomputable def L_eps (ε : ℝ) : ℝ :=
  1 + Real.log (1 / ε)

/-- `G3-5` density-increment exponent `E_5(ε) := 240 / ε`. -/
noncomputable def E_g3_5 (ε : ℝ) : ℝ :=
  240 / ε

/-- `G3-5` fractional output mass `α_5(ε) := (1 / 12) √(ε / L(ε))`. -/
noncomputable def α_g3_5 (ε : ℝ) : ℝ :=
  (1 / 12 : ℝ) * Real.sqrt (ε / L_eps ε)

/-- `G3-5` spectral ratio cap `κ_max^{(5)}(ε) := ε^{3/2} / (480 √L(ε))`. -/
noncomputable def κ_max_g3_5 (ε : ℝ) : ℝ :=
  ε ^ ((3 : ℝ) / 2) / (480 * Real.sqrt (L_eps ε))

/-- `G3-5` explicit Bernoulli cap floor `m_0^{(5)}(ε) = (1152 L / ε) ln(2400 L / ε)`. -/
noncomputable def m0_g3_5 (ε : ℝ) : ℝ :=
  (1152 * L_eps ε / ε) * Real.log (2400 * L_eps ε / ε)

/-- `G3-5` sparse threshold constant `M_5(ε, β) := (36,880 √L) / (β ε^{5/2})`. -/
noncomputable def M5_g3_5 (ε β : ℝ) : ℝ :=
  36880 * Real.sqrt (L_eps ε) / (β * ε ^ ((5 : ℝ) / 2))

/-- `G3-5` sparse threshold `n_1^{(5)}(ε, β) := (2 M_5 ln(6 M_5))^{4/β}`. -/
noncomputable def n1_g3_5 (ε β : ℝ) : ℝ :=
  (2 * M5_g3_5 ε β * Real.log (6 * M5_g3_5 ε β)) ^ (4 / β)

lemma L_eps_ge_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : 1 ≤ L_eps ε := by
  unfold L_eps
  have : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
  linarith [Real.log_nonneg this]

lemma ε_mul_L_eps_le_one {ε : ℝ} (hε0 : 0 < ε) : ε * L_eps ε ≤ 1 := by
  unfold L_eps
  have h := Real.log_le_sub_one_of_pos (div_pos one_pos hε0)
  have h1 : 1 + Real.log (1 / ε) ≤ 1 / ε := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
  rwa [mul_one_div_cancel hε0.ne'] at h2

lemma m0_g3_5_ge_8960 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    8960 < m0_g3_5 ε := by
  have hL1 : 1 ≤ L_eps ε := L_eps_ge_one hε0 hε1
  have hrat_ge : (1 : ℝ) ≤ L_eps ε / ε := (one_le_div hε0).mpr (by linarith)
  have h2400 : (2400 : ℝ) ≤ 2400 * L_eps ε / ε := by
    have : 2400 * L_eps ε / ε = 2400 * (L_eps ε / ε) := by ring
    rw [this]; nlinarith
  have hlog2400 : (7.78 : ℝ) < Real.log 2400 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    rw [show (7.78 : ℝ) = 8 - 11 / 50 by norm_num, Real.exp_sub, div_lt_iff₀ (Real.exp_pos _)]
    have hexp1_hi : Real.exp 1 < 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
    have he8 : Real.exp 8 < (2718281829 / 1000000000 : ℝ) ^ 8 := by
      have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h8]
      exact pow_lt_pow_left₀ hexp1_hi (Real.exp_pos 1).le (by norm_num)
    have htail : ∑ i ∈ Finset.range 5, (11 / 50 : ℝ) ^ i / (i.factorial : ℝ) ≤
        Real.exp (11 / 50 : ℝ) :=
      Real.sum_le_exp_of_nonneg (by norm_num) 5
    have hsum_val : (1246 / 1000 : ℝ) <
        ∑ i ∈ Finset.range 5, (11 / 50 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have hnum : (2718281829 / 1000000000 : ℝ) ^ 8 < 2400 * (1246 / 1000 : ℝ) := by norm_num
    nlinarith
  have hlog_ge : Real.log 2400 ≤ Real.log (2400 * L_eps ε / ε) :=
    Real.log_le_log (by norm_num) h2400
  unfold m0_g3_5
  have h1 : (1152 : ℝ) ≤ 1152 * L_eps ε / ε := by
    have : 1152 * L_eps ε / ε = 1152 * (L_eps ε / ε) := by ring
    rw [this]; nlinarith
  nlinarith

/-- Analytic Bernoulli tail bound for `G3-5`: for every `γ ≥ α_g3_5 ε` and `m ≥ m0_g3_5 ε`,
`((γ/2)/γ)^2 (m^2/2) exp(-2 (γ/2)^2 m) ≤ ε / 240`. -/
lemma g3_5_bernoulli_tail {ε γ m_r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hγ : α_g3_5 ε ≤ γ) (hm : m0_g3_5 ε ≤ m_r) :
    ((γ / 2) / γ) ^ 2 * (m_r ^ 2 / 2) * Real.exp (-2 * (γ - γ / 2) ^ 2 * m_r) ≤ ε / 240 := by
  set L : ℝ := L_eps ε
  have hL1 : 1 ≤ L := L_eps_ge_one hε0 hε1
  have hLpos : 0 < L := by linarith
  have hα_pos : 0 < α_g3_5 ε := by unfold α_g3_5; positivity
  have hγ_pos : 0 < γ := lt_of_lt_of_le hα_pos hγ
  have hm_pos : 0 < m_r := lt_of_lt_of_le (by linarith [m0_g3_5_ge_8960 hε0 hε1]) hm
  -- Step 1: reduce γ to α_5
  have hγ_sq : ε / (288 * L) ≤ (1 / 2 : ℝ) * γ ^ 2 := by
    have hα_sq : (α_g3_5 ε) ^ 2 = ε / (144 * L) := by
      unfold α_g3_5; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hle : (α_g3_5 ε) ^ 2 ≤ γ ^ 2 := by nlinarith
    have heq : (1 / 2 : ℝ) * (ε / (144 * L)) = ε / (288 * L) := by ring
    linarith only [hα_sq, hle, heq]
  have hsimp : ((γ / 2) / γ) ^ 2 * (m_r ^ 2 / 2) * Real.exp (-2 * (γ - γ / 2) ^ 2 * m_r) ≤
      (1 / 8 : ℝ) * (m_r ^ 2 * Real.exp (-(ε / (288 * L)) * m_r)) := by
    have hdiv : (γ / 2) / γ = 1 / 2 := by field_simp [hγ_pos.ne']
    rw [hdiv]
    have hexp_eq : -2 * (γ - γ / 2) ^ 2 * m_r = -((1 / 2 : ℝ) * γ ^ 2) * m_r := by ring
    rw [hexp_eq]
    have hexp_le : Real.exp (-((1 / 2 : ℝ) * γ ^ 2) * m_r) ≤
        Real.exp (-(ε / (288 * L)) * m_r) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hcoef : (1 / 2 : ℝ) ^ 2 * (m_r ^ 2 / 2) = (1 / 8 : ℝ) * m_r ^ 2 := by ring
    rw [hcoef]
    nlinarith [sq_nonneg m_r]
  -- Step 2: 4t - 2 ln m > ln(30 / ε) where t = ε m / (1152 L) ≥ ln(2400 L / ε)
  set C : ℝ := 1152 * L / ε
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set t : ℝ := m_r / C
  have ht_pos : 0 < t := div_pos hm_pos hC_pos
  have ht_ge : Real.log (2400 * L / ε) ≤ t := by
    dsimp [t, C]; unfold m0_g3_5 at hm
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog_m : Real.log m_r = Real.log C + Real.log t := by
    rw [show m_r = C * t by dsimp [t]; field_simp [hC_pos.ne'],
        Real.log_mul hC_pos.ne' ht_pos.ne']
  have h4t : (ε / (288 * L)) * m_r = 4 * t := by
    dsimp [t, C]; field_simp [hε0.ne', hLpos.ne']; ring
  have hlog_ineq : Real.log (30 / ε) < (ε / (288 * L)) * m_r - 2 * Real.log m_r := by
    rw [h4t, hlog_m]
    have hsplit : 4 * t - 2 * (Real.log C + Real.log t) =
        3 * t + (t - 2 * Real.log t) - 2 * Real.log C := by ring
    rw [hsplit]
    have h1 := sub_two_log_ge ht_pos
    have hlog2400 : Real.log (2400 * L / ε) = Real.log 2400 + Real.log (L / ε) := by
      rw [show 2400 * L / ε = 2400 * (L / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlogC : Real.log C = Real.log 1152 + Real.log (L / ε) := by
      dsimp [C]
      rw [show 1152 * L / ε = 1152 * (L / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog30 : Real.log (30 / ε) = Real.log 30 + Real.log (1 / ε) := by
      rw [show 30 / ε = 30 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog_inv_le : Real.log (1 / ε) ≤ Real.log (L / ε) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hL1 hε0.le)
    -- Reduce to: log 30 + 2 log 2 + 2 log 1152 < 3 log 2400 + 2
    have hconst : Real.log 30 + 2 * Real.log 2 + 2 * Real.log 1152 < 3 * Real.log 2400 + 2 := by
      rw [← Real.exp_lt_exp]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
      have h2 : Real.exp (2 * Real.log 2) = 4 := by
        rw [show (2 : ℝ) * Real.log 2 = (2 : ℕ) * Real.log 2 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
      have h1152 : Real.exp (2 * Real.log 1152) = 1152 ^ 2 := by
        rw [show (2 : ℝ) * Real.log 1152 = (2 : ℕ) * Real.log 1152 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have h2400 : Real.exp (3 * Real.log 2400) = 2400 ^ 3 := by
        rw [show (3 : ℝ) * Real.log 2400 = (3 : ℕ) * Real.log 2400 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have he2 : (27 / 10 : ℝ) ^ 2 < Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      rw [h2, h1152, h2400]
      nlinarith
    linarith
  have htail_lt : m_r ^ 2 * Real.exp (-(ε / (288 * L)) * m_r) < ε / 30 := by
    have hneg : 2 * Real.log m_r - (ε / (288 * L)) * m_r < Real.log (ε / 30) := by
      have hinv : Real.log (ε / 30) = -Real.log (30 / ε) := by rw [← Real.log_inv, inv_div]
      linarith
    have hexp := Real.exp_lt_exp.mpr hneg
    rw [Real.exp_log (by positivity), Real.exp_sub,
        show (2 : ℝ) * Real.log m_r = (2 : ℕ) * Real.log m_r by norm_num,
        Real.exp_nat_mul, Real.exp_log hm_pos, div_eq_mul_inv, ← Real.exp_neg,
        show -((ε / (288 * L)) * m_r) = -(ε / (288 * L)) * m_r by ring] at hexp
    exact hexp
  linarith

/-- Analytic initial excess bound for `G3-5`: `(2 / α_5)^{ε/240} - 1 + ε/240 ≤ 0.02 ε L`. -/
lemma g3_5_init_excess_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (2 / α_g3_5 ε) ^ (ε / 240) - 1 + ε / 240 ≤ 0.02 * ε * L_eps ε := by
  set L : ℝ := L_eps ε
  have hL1 : 1 ≤ L := L_eps_ge_one hε0 hε1
  have hεL1 : ε * L ≤ 1 := ε_mul_L_eps_le_one hε0
  have h2α : 2 / α_g3_5 ε = 24 * Real.sqrt (L / ε) := by
    unfold α_g3_5
    rw [Real.sqrt_div hε0.le, Real.sqrt_div (by linarith : 0 ≤ L)]
    field_simp [Real.sqrt_pos.mpr hε0, Real.sqrt_pos.mpr (by linarith : 0 < L)]
    ring
  rw [h2α, Real.rpow_def_of_pos (by positivity)]
  set x : ℝ := Real.log (24 * Real.sqrt (L / ε)) * (ε / 240)
  have hlog_ub : Real.log (24 * Real.sqrt (L / ε)) ≤ 3.2 * L := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity),
        Real.log_div (by linarith) hε0.ne']
    have hlogL : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hlog_inv : -Real.log ε = L - 1 := by
      dsimp [L, L_eps]; rw [one_div, Real.log_inv]; ring
    have hlog24 := log_24_lt
    linarith
  have hx_le : x ≤ (3.2 / 240) * (ε * L) := by
    dsimp [x]
    have := mul_le_mul_of_nonneg_right hlog_ub (by positivity : 0 ≤ ε / 240)
    linarith
  have hx_lt1 : x < 0.014 := by nlinarith
  have hexp_le : Real.exp x - 1 ≤ x / (1 - x) := exp_sub_one_le_div (by linarith)
  have hdiv_le : x / (1 - x) ≤ 1.015 * x := by
    rw [div_le_iff₀ (by linarith)]
    have hx0 : 0 ≤ x := by
      dsimp [x]
      have hge1 : (1 : ℝ) ≤ 24 * Real.sqrt (L / ε) := by
        have : (1 : ℝ) ≤ Real.sqrt (L / ε) := by
          rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div hε0]; linarith
        linarith
      exact mul_nonneg (Real.log_nonneg hge1) (by positivity)
    nlinarith
  nlinarith

/-- Analytic halting-zone excess bound for `G3-5`: for any `D_R ≥ (1/6) √(ε L)`,
`(2 / D_R)^{ε/240} - 1 + ε/240 ≤ 0.0148 ε L`. -/
lemma g3_5_halt_excess_le {ε D_R : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hD : (1 / 6 : ℝ) * Real.sqrt (ε * L_eps ε) ≤ D_R) :
    (2 / D_R) ^ (ε / 240) - 1 + ε / 240 ≤ 0.0148 * ε * L_eps ε := by
  set L : ℝ := L_eps ε
  have hL1 : 1 ≤ L := L_eps_ge_one hε0 hε1
  have hεL1 : ε * L ≤ 1 := ε_mul_L_eps_le_one hε0
  have hD_pos : 0 < D_R := lt_of_lt_of_le (by positivity) hD
  have h2D_le : 2 / D_R ≤ 12 / Real.sqrt ε := by
    have hsq_ge : Real.sqrt ε ≤ Real.sqrt (ε * L) := Real.sqrt_le_sqrt (by nlinarith)
    rw [div_le_div_iff₀ hD_pos (Real.sqrt_pos.mpr hε0)]
    nlinarith
  have hpow_le : (2 / D_R) ^ (ε / 240) ≤ (12 / Real.sqrt ε) ^ (ε / 240) :=
    Real.rpow_le_rpow (by positivity) h2D_le (by positivity)
  rw [Real.rpow_def_of_pos (by positivity : 0 < 12 / Real.sqrt ε)] at hpow_le
  set y : ℝ := Real.log (12 / Real.sqrt ε) * (ε / 240)
  have hlog_ub : Real.log (12 / Real.sqrt ε) ≤ 2.5 * L := by
    rw [Real.log_div (by norm_num) (Real.sqrt_pos.mpr hε0).ne', Real.log_sqrt hε0.le]
    have hlog_inv : -Real.log ε = L - 1 := by
      dsimp [L, L_eps]; rw [one_div, Real.log_inv]; ring
    have hlog12 := log_12_lt
    linarith
  have hy_le : y ≤ (2.5 / 240) * (ε * L) := by
    dsimp [y]
    have := mul_le_mul_of_nonneg_right hlog_ub (by positivity : 0 ≤ ε / 240)
    linarith
  have hy0 : 0 ≤ y := by
    dsimp [y]
    have hge1 : (1 : ℝ) ≤ 12 / Real.sqrt ε := by
      rw [one_le_div (Real.sqrt_pos.mpr hε0)]
      have : Real.sqrt ε ≤ 1 := by
        calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
          _ = 1 := Real.sqrt_one
      linarith
    exact mul_nonneg (Real.log_nonneg hge1) (by positivity)
  have hy_lt : y < 0.011 := by nlinarith
  have hexp_le : Real.exp y - 1 ≤ y / (1 - y) := exp_sub_one_le_div (by linarith)
  have hdiv_le : y / (1 - y) ≤ 1.012 * y := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hε_le_εL : ε ≤ ε * L := by
    have := mul_le_mul_of_nonneg_left hL1 hε0.le; linarith only [this]
  have hεL0 : 0 ≤ ε * L := mul_nonneg hε0.le (by linarith only [hL1])
  have hassoc : (0.0148 : ℝ) * ε * L = 0.0148 * (ε * L) := by ring
  linarith only [hpow_le, hexp_le, hdiv_le, hy_le, hε_le_εL, hεL0, hassoc]

/-- Helper: numeric halting-zone lower bound for `G3-5`. -/
lemma g3_5_halt_floor_numeric {ε D εt κ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hD_pos : 0 < D) (hD_lt_14 : D < 1 / 4)
    (hD_lt_sq : D < (1 / 4 : ℝ) * Real.sqrt (ε * L_eps ε))
    (hεt0 : 0 ≤ εt) (hεt_le : εt ≤ 0.0148 * ε * L_eps ε)
    (_hκ0 : 0 ≤ κ) (hκ_cap : κ ≤ κ_max_g3_5 ε) :
    let L : ℝ := L_eps ε
    let τ : ℝ := εt + Real.sqrt (εt * (1 + εt))
    1 - 0.2528 * ε * L < 1 - (D ^ 2 + 2 * D * τ) / (1 - D) ^ 2 - κ / (1 - D) := by
  intro L τ
  have hL1 : 1 ≤ L := L_eps_ge_one hε0 hε1
  have hLpos : 0 < L := by linarith
  have hεL1 : ε * L ≤ 1 := ε_mul_L_eps_le_one hε0
  have hεL_pos : 0 < ε * L := mul_pos hε0 hLpos
  have hτ_le : τ ≤ 0.138 * Real.sqrt (ε * L) := by
    have hεt_ub1 : εt ≤ 0.0148 := by
      have : 0.0148 * ε * L = 0.0148 * (ε * L) := by ring
      linarith
    have hsq_ub : Real.sqrt (εt * (1 + εt)) ≤ 0.123 * Real.sqrt (ε * L) := by
      have h1 : εt * (1 + εt) ≤ (0.123 * Real.sqrt (ε * L)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hεL_pos.le]
        have hprod : εt * (1 + εt) ≤ (0.0148 * ε * L) * 1.0148 := by nlinarith
        have hnum : (0.0148 * ε * L) * 1.0148 = 0.0148 * 1.0148 * (ε * L) := by ring
        nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    have hεt_sq : εt ≤ 0.0148 * Real.sqrt (ε * L) := by
      have hsq : Real.sqrt (ε * L) ^ 2 = ε * L := Real.sq_sqrt hεL_pos.le
      have hle1 : Real.sqrt (ε * L) ≤ 1 := by
        calc Real.sqrt (ε * L) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hεL1
          _ = 1 := Real.sqrt_one
      have : ε * L ≤ Real.sqrt (ε * L) := by nlinarith [Real.sqrt_nonneg (ε * L)]
      have hmul : 0.0148 * ε * L = 0.0148 * (ε * L) := by ring
      linarith
    dsimp [τ]; linarith
  have h1D_gt : (3 / 4 : ℝ) < 1 - D := by linarith
  have hterm1 : (D ^ 2 + 2 * D * τ) / (1 - D) ^ 2 < 0.25 * ε * L := by
    rw [div_lt_iff₀ (sq_pos_of_pos (by linarith))]
    have hD2 : D ^ 2 < (1 / 16 : ℝ) * (ε * L) := by
      have hsq : ((1 / 4 : ℝ) * Real.sqrt (ε * L)) ^ 2 = (1 / 16 : ℝ) * (ε * L) := by
        rw [mul_pow, Real.sq_sqrt hεL_pos.le]; ring
      nlinarith
    have h2Dτ : 2 * D * τ < (2 * (1 / 4) * 0.138) * (ε * L) := by
      have hτ0 : 0 ≤ τ := by dsimp [τ]; positivity
      have hsq : Real.sqrt (ε * L) * Real.sqrt (ε * L) = ε * L := Real.mul_self_sqrt hεL_pos.le
      have h1 : 2 * D * τ ≤ 2 * D * (0.138 * Real.sqrt (ε * L)) := by nlinarith
      have h2 : 2 * D * (0.138 * Real.sqrt (ε * L)) <
          2 * ((1 / 4) * Real.sqrt (ε * L)) * (0.138 * Real.sqrt (ε * L)) := by nlinarith
      nlinarith
    have hden_lb : (9 / 16 : ℝ) < (1 - D) ^ 2 := by nlinarith
    have hmul : (0.25 : ℝ) * ε * L * (1 - D) ^ 2 = (0.25 * (1 - D) ^ 2) * (ε * L) := by ring
    nlinarith
  have hterm2 : κ / (1 - D) < 0.0028 * ε * L := by
    have hκ_εL : κ ≤ (1 / 480 : ℝ) * (ε * L) := by
      have hε32 : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
        rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hε0,
            Real.rpow_one, Real.sqrt_eq_rpow]
      have hsqε : Real.sqrt ε ≤ 1 := by
        calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
          _ = 1 := Real.sqrt_one
      have hsqL : (1 : ℝ) ≤ Real.sqrt L := by
        rw [Real.le_sqrt (by norm_num) hLpos.le, one_pow]; exact hL1
      have h1 : κ_max_g3_5 ε ≤ (1 / 480 : ℝ) * ε := by
        unfold κ_max_g3_5; rw [hε32, div_le_iff₀ (by positivity)]; nlinarith
      have h2 : ε ≤ ε * L := by nlinarith
      linarith
    rw [div_lt_iff₀ (by linarith)]
    have hmul : (0.0028 : ℝ) * ε * L * (1 - D) = (0.0028 * (1 - D)) * (ε * L) := by ring
    nlinarith
  linarith

/-- Helper: universal fractional cap at any `γ ∈ [α_g3_5 ε, 1]` from `(AC)` at `E_g3_5 ε`. -/
lemma g3_5_cap_at {m : ℕ} (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm_ge : m0_g3_5 ε ≤ (m : ℝ))
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac_5 : HasAllScaleCap G' Finset.univ (E_g3_5 ε))
    (hγα : α_g3_5 ε ≤ γ) (hγ1 : γ ≤ 1) :
    HasFractionalCap (adjMat G') γ
      ((1 + ((2 / γ) ^ (ε / 240) - 1 + ε / 240)) * quadDensity G' Finset.univ) := by
  set L : ℝ := L_eps ε
  have hL1 : 1 ≤ L := L_eps_ge_one hε0 hε1
  have hLpos : 0 < L := by linarith
  have hm_gt_8960 : (8960 : ℝ) < (m : ℝ) := lt_of_lt_of_le (m0_g3_5_ge_8960 hε0 hε1) hm_ge
  have hm_ge2 : 2 ≤ m := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (m : ℝ))
  have hα_pos : 0 < α_g3_5 ε := by unfold α_g3_5; positivity
  have hγ_pos : 0 < γ := lt_of_lt_of_le hα_pos hγα
  have hm_2g : 2 / (γ / 2) ≤ (m : ℝ) := by
    have h1 : 2 / (γ / 2) ≤ 4 / α_g3_5 ε := by
      rw [show 2 / (γ / 2) = 4 / γ by ring]
      exact div_le_div_of_nonneg_left (by norm_num) hα_pos hγα
    have h2 : 4 / α_g3_5 ε = 48 * Real.sqrt (L / ε) := by
      unfold α_g3_5
      rw [Real.sqrt_div hε0.le, Real.sqrt_div hLpos.le]
      field_simp [Real.sqrt_pos.mpr hε0, Real.sqrt_pos.mpr hLpos]; ring
    have hsq_le : Real.sqrt (L / ε) ≤ L / ε := by
      have hge1 : (1 : ℝ) ≤ L / ε := (one_le_div hε0).mpr (by linarith)
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    have hlog_ge : (7 : ℝ) ≤ Real.log (2400 * L / ε) := by
      have h2400 : (2400 : ℝ) ≤ 2400 * L / ε := by
        rw [show 2400 * L / ε = 2400 * (L / ε) by ring]
        have hge1 : (1 : ℝ) ≤ L / ε := (one_le_div hε0).mpr (by linarith)
        nlinarith
      have hlog2400 : (7 : ℝ) < Real.log 2400 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        have he7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he7]
        have ha : Real.exp 1 ^ 7 < (30 / 11 : ℝ) ^ 7 :=
          pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
        have hb : (30 / 11 : ℝ) ^ 7 < 2400 := by norm_num
        linarith
      linarith [Real.log_le_log (by norm_num) h2400]
    have hm_lb : 1152 * (L / ε) * 7 ≤ (m : ℝ) := by
      have h1 : 1152 * (L / ε) * 7 ≤ m0_g3_5 ε := by
        unfold m0_g3_5
        have : 1152 * L / ε = 1152 * (L / ε) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      linarith
    linarith
  have hdisc_γ := hasAllScaleCap_to_fixed_cap G' (by unfold E_g3_5; positivity)
    (by positivity : 0 < γ / 2) hm_2g hac_5
  have h1E : 1 / E_g3_5 ε = ε / 240 := by unfold E_g3_5; field_simp
  have h1g : 1 / (γ / 2) = 2 / γ := by ring
  have hdisc_γ' : ∀ S : Finset (Fin m), (γ / 2) * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + ((2 / γ) ^ (ε / 240) - 1)) * combDensity G' Finset.univ *
          ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    intro S hS
    have h := hdisc_γ S hS
    rw [h1E, h1g] at h
    have hsimp : 1 + ((2 / γ) ^ (ε / 240) - 1) = (2 / γ) ^ (ε / 240) := by ring
    rwa [hsimp]
  have hε0_nonneg : 0 ≤ (2 / γ) ^ (ε / 240) - 1 := by
    have h2g1 : (1 : ℝ) ≤ 2 / γ := by rw [one_le_div hγ_pos]; linarith
    linarith [Real.one_le_rpow h2g1 (by positivity : 0 ≤ ε / 240)]
  have htail := g3_5_bernoulli_tail hε0 hε1 hγα hm_ge
  have hraw := lemma3_2_bernoulli_cap_general hm_ge2 G' (by positivity : 0 < γ / 2)
    (by linarith : γ / 2 < γ) hε0_nonneg hp'_pos hdisc_γ' htail
  have hadd : 1 + ((2 / γ) ^ (ε / 240) - 1 + ε / 240) =
      1 + ((2 / γ) ^ (ε / 240) - 1) + ε / 240 := by ring
  rw [hadd]; exact hraw

/-- Helper: Bernoulli rounding concentration check for `G3-5`. -/
lemma g3_5_conc_check {m n : ℕ} {ε p' d_min : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm1_pos : 0 < (m : ℝ) - 1) (hp'_pos : 0 < p')
    (hd_lb : (1 / 2) * α_g3_5 ε * (((m : ℝ) - 1) * p') < d_min)
    (hround : (4610 * Real.sqrt (L_eps ε) / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) ≤
      ((m : ℝ) - 1) * p') :
    Real.log (2 * (n : ℝ) + 1) < ε ^ 2 / 192 * d_min := by
  set L : ℝ := L_eps ε
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) (L_eps_ge_one hε0 hε1)
  have h1 : (ε ^ 2 / 192) * ((1 / 2) * α_g3_5 ε * (((m : ℝ) - 1) * p')) < ε ^ 2 / 192 * d_min :=
    mul_lt_mul_of_pos_left hd_lb (by positivity)
  have hcoef : (ε ^ 2 / 192) * ((1 / 2) * α_g3_5 ε) = ε ^ ((5 : ℝ) / 2) / (4608 * Real.sqrt L) := by
    unfold α_g3_5; dsimp [L]
    rw [show ((5 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_two,
        ← Real.sqrt_eq_rpow, Real.sqrt_div hε0.le]
    field_simp [Real.sqrt_pos.mpr hLpos]; ring
  have hle : ε ^ ((5 : ℝ) / 2) / (4610 * Real.sqrt L) ≤
      ε ^ ((5 : ℝ) / 2) / (4608 * Real.sqrt L) :=
    div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hε0 _).le (by positivity)
      (by nlinarith [Real.sqrt_pos.mpr hLpos])
  have hmul := mul_le_mul_of_nonneg_left hround (by positivity : 0 ≤ ε ^ ((5 : ℝ) / 2) / (4610 * Real.sqrt L))
  have hcancel : ε ^ ((5 : ℝ) / 2) / (4610 * Real.sqrt L) *
      (4610 * Real.sqrt L / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1)) =
      Real.log (2 * (n : ℝ) + 1) := by
    field_simp [(Real.rpow_pos_of_pos hε0 _).ne', (Real.sqrt_pos.mpr hLpos).ne']
  have hstep := mul_le_mul_of_nonneg_right hle (mul_pos hm1_pos hp'_pos).le
  have hassoc : (ε ^ 2 / 192) * ((1 / 2) * α_g3_5 ε * (((m : ℝ) - 1) * p')) =
      (ε ^ ((5 : ℝ) / 2) / (4608 * Real.sqrt L)) * (((m : ℝ) - 1) * p') := by
    rw [← mul_assoc, hcoef]
  linarith

/-- **Theorem 1(3b) (`G3-5` Zero-Increment Adaptive-Cap Core — Black Box for `G3-5`, Thm 2(2.1), & Thm 3(2A)).**
Given `G'` on `m ≤ n` vertices obeying `(AC)` at ANY `E ≥ 240 / ε`, with `m ≥ m_0^{(5)}(ε)`,
`λ_max(P A P) ≤ κ_max^{(5)}(ε) ((m - 1) p')`, and `(m - 1) p' ≥ (4610 √L / ε^{5/2}) ln(2n+1)`,
extracts a `(1 + ε)`-nearly regular induced subgraph `G'[R]` with `δ(G'[R]) ≥ 1` and
`|R| > (1 / 14) √(ε / L) m`. -/
theorem theorem_g3_5_zero_increment_core {m n : ℕ} (hmn : m ≤ n)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {ε E Λ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hE_ge : E_g3_5 ε ≤ E)
    (hspec : CenteredSpectralCap (adjMat G') Λ)
    (hm_ge : m0_g3_5 ε ≤ (m : ℝ))
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ E)
    (hΛ : Λ ≤ κ_max_g3_5 ε * (((m : ℝ) - 1) * combDensity G' Finset.univ))
    (hround : (4610 * Real.sqrt (L_eps ε) / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) ≤
      ((m : ℝ) - 1) * combDensity G' Finset.univ) :
    ∃ R : Finset (Fin m),
      IsNearlyRegular G' R (1 + ε) ∧
      HasPosMinDeg G' R ∧
      (1 / 14 : ℝ) * Real.sqrt (ε / L_eps ε) * (m : ℝ) < (R.card : ℝ) := by
  set L : ℝ := L_eps ε
  have hL1 : 1 ≤ L := L_eps_ge_one hε0 hε1
  have hLpos : 0 < L := by linarith
  have hεL1 : ε * L ≤ 1 := ε_mul_L_eps_le_one hε0
  have hεL_pos : 0 < ε * L := mul_pos hε0 hLpos
  have hsq_εL_le1 : Real.sqrt (ε * L) ≤ 1 := by
    calc Real.sqrt (ε * L) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hεL1
      _ = 1 := Real.sqrt_one
  have hm_gt_8960 : (8960 : ℝ) < (m : ℝ) := lt_of_lt_of_le (m0_g3_5_ge_8960 hε0 hε1) hm_ge
  have hm_ge2 : 2 ≤ m := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (m : ℝ))
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set p' : ℝ := combDensity G' Finset.univ
  set ρ' : ℝ := quadDensity G' Finset.univ
  have hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, adjMat G' i j) / ((m : ℝ) ^ 2) := by
    dsimp [ρ', quadDensity]; rw [Fintype.card_fin, doubleEdgeCount_cast_eq_sum_adjMat]
  have hmρ'_eq : (m : ℝ) * ρ' = ((m : ℝ) - 1) * p' := by
    dsimp [ρ', p']
    have h := quadDensity_eq_combDensity G' Finset.univ (by simpa using hm_ge2)
    rw [Finset.card_univ, Fintype.card_fin] at h; rw [h]; field_simp
  have hρ'_pos : 0 < ρ' := by
    have : 0 < (m : ℝ) * ρ' := by rw [hmρ'_eq]; exact mul_pos hm1_pos hp'_pos
    nlinarith
  have hac_5 : HasAllScaleCap G' Finset.univ (E_g3_5 ε) :=
    hasAllScaleCap_mono_E G' (by unfold E_g3_5; positivity) hE_ge hac
  set α : ℝ := α_g3_5 ε
  set η_stop : ℝ := (1 / 6 : ℝ) * Real.sqrt (ε * L)
  have hα_pos : 0 < α := by dsimp [α, α_g3_5]; positivity
  have hη_pos : 0 < η_stop := by dsimp [η_stop]; positivity
  have hα_le_half_η : α ≤ (1 / 2) * η_stop := by
    dsimp [α, α_g3_5, η_stop]
    have hle : ε / L ≤ ε * L := by rw [div_le_iff₀ hLpos]; nlinarith [sq_nonneg (L - 1)]
    linarith [Real.sqrt_le_sqrt hle]
  have hη_le_16 : η_stop ≤ 1 / 6 := by dsimp [η_stop]; linarith
  have hηα_le_14 : η_stop + α ≤ (1 / 4 : ℝ) * Real.sqrt (ε * L) := by
    dsimp [η_stop] at hα_le_half_η ⊢; linarith only [hα_le_half_η]
  have hηα_le_num : η_stop + α ≤ 1 / 4 := by nlinarith
  have hbudget : η_stop + 2 * α < 1 := by linarith
  set C_init : ℝ := 1 + 0.02 * ε * L
  have hinit : ∀ w ∈ boxPolytope Finset.univ α,
      F_sh (adjMat G') Λ w ≤ (1 / 2) * α ^ 2 * C_init * ρ' := by
    intro w hw
    have hcap_α := g3_5_cap_at G' hε0 hε1 hm_ge hp'_pos hac_5 le_rfl (by linarith)
    have hcw := hcap_α w hw.1 (by rw [hw.2.2])
    rw [hw.2.2] at hcw
    have hex := g3_5_init_excess_le hε0 hε1
    unfold F_sh; rw [quadForm_shiftedMat]
    have hsq_nonneg : 0 ≤ Λ * ∑ i : Fin m, (w i) ^ 2 :=
      mul_nonneg hspec.1 (Finset.sum_nonneg (fun i _ => sq_nonneg (w i)))
    have hnum1 : quadForm (adjMat G') w ≤ C_init * ρ' * (α * (m : ℝ)) ^ 2 := by
      have : (1 + ((2 / α) ^ (ε / 240) - 1 + ε / 240)) * ρ' ≤ C_init * ρ' :=
        mul_le_mul_of_nonneg_right (by dsimp [C_init]; linarith) hρ'_pos.le
      exact le_trans hcw (mul_le_mul_of_nonneg_right this (sq_nonneg _))
    have hdiv := div_le_div_of_nonneg_right (show quadForm (adjMat G') w - Λ * ∑ i, (w i) ^ 2 ≤
      C_init * ρ' * (α * (m : ℝ)) ^ 2 by linarith) (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    have hrhs : C_init * ρ' * (α * (m : ℝ)) ^ 2 / (2 * (m : ℝ) ^ 2) =
        (1 / 2) * α ^ 2 * C_init * ρ' := by field_simp
    linarith
  set κ : ℝ := Λ / ((m : ℝ) * ρ')
  have hκ0 : 0 ≤ κ := div_nonneg hspec.1 (mul_pos hm_r hρ'_pos).le
  have hκ_cap : κ ≤ κ_max_g3_5 ε := by
    dsimp [κ]; rw [hmρ'_eq, div_le_iff₀ (mul_pos hm1_pos hp'_pos)]; exact hΛ
  have hκ_480 : κ ≤ 1 / 480 := by
    have h1 : κ_max_g3_5 ε ≤ 1 / 480 := by
      unfold κ_max_g3_5
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hε32 : ε ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
      have hsqL : (1 : ℝ) ≤ Real.sqrt (L_eps ε) := by
        rw [Real.le_sqrt (by norm_num) hLpos.le, one_pow]; exact hL1
      nlinarith
    linarith
  have hεt_half : (2 / (1 / 2 : ℝ)) ^ (ε / 240) - 1 + ε / 240 ≤ 0.0101 := by
    rw [show (2 / (1 / 2 : ℝ)) = 4 by norm_num, Real.rpow_def_of_pos (by norm_num)]
    have hlog4 := log_four_lt_46_div_33
    have hx_le : Real.log 4 * (ε / 240) ≤ (46 / 33) * (1 / 240) := by
      have h1 : Real.log 4 * (ε / 240) ≤ Real.log 4 * (1 / 240) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.log_nonneg (by norm_num))
      linarith
    have hx0 : 0 ≤ Real.log 4 * (ε / 240) := mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
    have hexp := exp_sub_one_le_div (by linarith : Real.log 4 * (ε / 240) < 1)
    have hdiv : Real.log 4 * (ε / 240) / (1 - Real.log 4 * (ε / 240)) ≤ 0.0059 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hcap_half : HasFractionalCap (adjMat G') (1 / 2) ((1 + 0.0101) * ρ') := by
    have hα_half : α_g3_5 ε ≤ 1 / 2 := by change α ≤ 1 / 2; linarith only [hηα_le_num, hη_pos]
    have hraw := g3_5_cap_at G' hε0 hε1 hm_ge hp'_pos hac_5 hα_half (by norm_num)
    intro w hw hsum
    have h1 := hraw w hw hsum
    have h2 : (1 + ((2 / (1 / 2 : ℝ)) ^ (ε / 240) - 1 + ε / 240)) * ρ' ≤ (1 + 0.0101) * ρ' :=
      mul_le_mul_of_nonneg_right (by linarith only [hεt_half]) hρ'_pos.le
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  have hfloor_mid : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ η_stop + α →
      (0.74 : ℝ) * ρ' < shiftedDensity (adjMat G') Λ S := by
    intro S hη_le
    have hη_14 : 1 - (S.card : ℝ) / (m : ℝ) ≤ 1 / 4 := by linarith only [hη_le, hηα_le_num]
    have hS_pos : 0 < S.card := by
      have h1 : (3 / 4 : ℝ) ≤ (S.card : ℝ) / (m : ℝ) := by linarith only [hη_14]
      have h2 : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) ((le_div_iff₀ hm_r).mp h1)
      exact_mod_cast h2
    have hη0 : 0 ≤ 1 - (S.card : ℝ) / (m : ℝ) := by
      have hle : (S.card : ℝ) ≤ (m : ℝ) := by
        have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
      linarith only [(div_le_one hm_r).mpr hle]
    have hbw2 := lemma2_1_unconditional_closed_form hm_pos (adjMat G') (adjMat_symm G')
      (adjMat_nonneg G') Λ (1 / 2) 0.0101 hspec.1 (by norm_num) (by norm_num)
      ρ' hρ'_def hρ'_pos hcap_half S hS_pos (by linarith only [hη_14])
    have hmono := lemma2_1_closed_form_anti (ε_tilde := 0.0101) (κ := κ)
      (by norm_num) hκ0 hη0 hη_14 (by norm_num)
    have hdiv_κ : κ / (1 - 1 / 4) ≤ (1 / 480 : ℝ) / (1 - 1 / 4) :=
      div_le_div_of_nonneg_right hκ_480 (by norm_num)
    have hnum : (0.74 : ℝ) <
        1 - 2 * ((1 / 4 : ℝ) / (1 - 1 / 4)) ^ 2 -
        0.0101 * ((1 + 1 / 4) / (1 - 1 / 4)) ^ 2 - (1 / 480 : ℝ) / (1 - 1 / 4) := by norm_num
    exact (lt_div_iff₀ hρ'_pos).mp (by linarith only [hbw2, hmono, hdiv_κ, hnum])
  have hfloor_act : ∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) < η_stop →
      (0.85 : ℝ) * ρ' < shiftedDensity (adjMat G') Λ S := by
    intro S hη_lt
    have hη_16 : 1 - (S.card : ℝ) / (m : ℝ) ≤ 1 / 6 := by linarith only [hη_lt, hη_le_16]
    have hS_pos : 0 < S.card := by
      have h1 : (5 / 6 : ℝ) ≤ (S.card : ℝ) / (m : ℝ) := by linarith only [hη_16]
      have h2 : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) ((le_div_iff₀ hm_r).mp h1)
      exact_mod_cast h2
    have hη0 : 0 ≤ 1 - (S.card : ℝ) / (m : ℝ) := by
      have hle : (S.card : ℝ) ≤ (m : ℝ) := by
        have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
      linarith only [(div_le_one hm_r).mpr hle]
    have hbw2 := lemma2_1_unconditional_closed_form hm_pos (adjMat G') (adjMat_symm G')
      (adjMat_nonneg G') Λ (1 / 2) 0.0101 hspec.1 (by norm_num) (by norm_num)
      ρ' hρ'_def hρ'_pos hcap_half S hS_pos (by linarith only [hη_16])
    have hmono := lemma2_1_closed_form_anti (ε_tilde := 0.0101) (κ := κ)
      (by norm_num) hκ0 hη0 hη_16 (by norm_num)
    have hdiv_κ : κ / (1 - 1 / 6) ≤ (1 / 480 : ℝ) / (1 - 1 / 6) :=
      div_le_div_of_nonneg_right hκ_480 (by norm_num)
    have hnum : (0.85 : ℝ) <
        1 - 2 * ((1 / 6 : ℝ) / (1 - 1 / 6)) ^ 2 -
        0.0101 * ((1 + 1 / 6) / (1 - 1 / 6)) ^ 2 - (1 / 480 : ℝ) / (1 - 1 / 6) := by norm_num
    exact (lt_div_iff₀ hρ'_pos).mp (by linarith only [hbw2, hmono, hdiv_κ, hnum])
  set c_halt : ℝ := 1 - 0.2528 * ε * L
  have hfloor_halt : ∀ S : Finset (Fin m),
      η_stop ≤ 1 - (S.card : ℝ) / (m : ℝ) →
      1 - (S.card : ℝ) / (m : ℝ) < η_stop + α →
      c_halt * ρ' < shiftedDensity (adjMat G') Λ S := by
    intro S hD_ge hD_lt
    set D : ℝ := 1 - (S.card : ℝ) / (m : ℝ)
    have hD_pos : 0 < D := lt_of_lt_of_le hη_pos hD_ge
    have hD_lt_14 : D < 1 / 4 := lt_of_lt_of_le hD_lt hηα_le_num
    have hD_lt_sq : D < (1 / 4 : ℝ) * Real.sqrt (ε * L) := lt_of_lt_of_le hD_lt hηα_le_14
    have hS_pos : 0 < S.card := by
      have h1 : (3 / 4 : ℝ) < (S.card : ℝ) / (m : ℝ) := by dsimp [D] at hD_lt_14; linarith only [hD_lt_14]
      have h2 : (0 : ℝ) < (S.card : ℝ) := lt_trans (by positivity) ((lt_div_iff₀ hm_r).mp h1)
      exact_mod_cast h2
    have hS_lt_m : S.card < m := by
      have h1 : (S.card : ℝ) / (m : ℝ) < 1 := by dsimp [D] at hD_pos; linarith only [hD_pos]
      exact_mod_cast (div_lt_one hm_r).mp h1
    have hα_le_D : α_g3_5 ε ≤ D := by change α ≤ D; linarith only [hα_le_half_η, hη_pos, hD_ge]
    have hcap_D := g3_5_cap_at G' hε0 hε1 hm_ge hp'_pos hac_5 hα_le_D (by linarith only [hD_lt_14])
    set εt : ℝ := (2 / D) ^ (ε / 240) - 1 + ε / 240
    have hεt0 : 0 ≤ εt := by
      have h2D1 : (1 : ℝ) ≤ 2 / D := by rw [one_le_div hD_pos]; linarith only [hD_lt_14]
      have hpow := Real.one_le_rpow h2D1 (by positivity : 0 ≤ ε / 240)
      dsimp [εt]; linarith only [hpow, hε0]
    have hεt_le : εt ≤ 0.0148 * ε * L := g3_5_halt_excess_le hε0 hε1 hD_ge
    have hsharp := lemma2_1_exact_sharp hm_pos (adjMat G') (adjMat_symm G') (adjMat_nonneg G')
      Λ D εt hspec.1 hεt0 ρ' hρ'_def hρ'_pos hcap_D S hS_pos hS_lt_m le_rfl
    have hnum := g3_5_halt_floor_numeric hε0 hε1 hD_pos hD_lt_14 hD_lt_sq hεt0 hεt_le hκ0 hκ_cap
    dsimp only at hsharp hnum
    exact (lt_div_iff₀ hρ'_pos).mp (by dsimp [c_halt, D, κ] at hnum ⊢; linarith only [hsharp, hnum])
  have hcontra : C_init * Real.exp (-(ε / 2) * η_stop / α) ≤ c_halt := by
    have hexp_eq : -(ε / 2) * η_stop / α = -(ε * L) := by
      dsimp [α, α_g3_5, η_stop]
      rw [Real.sqrt_div hε0.le, Real.sqrt_mul hε0.le]
      have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
      field_simp [Real.sqrt_pos.mpr hε0, Real.sqrt_pos.mpr hLpos]
      nlinarith only [hsqL]
    rw [hexp_eq]
    have hexp_ub := exp_neg_le_one_sub_063 hεL_pos.le hεL1
    have hmul := mul_le_mul_of_nonneg_left hexp_ub (by dsimp [C_init]; positivity : 0 ≤ C_init)
    dsimp [C_init, c_halt] at hmul ⊢
    have hexp_poly : (1 + 0.02 * ε * L) * (1 - 0.63 * (ε * L)) =
        1 - 0.61 * (ε * L) - 0.0126 * (ε * L) ^ 2 := by ring
    have hc_eq : 1 - 0.2528 * ε * L = 1 - 0.2528 * (ε * L) := by ring
    have hsq0 : 0 ≤ (ε * L) ^ 2 := sq_nonneg (ε * L)
    linarith only [hmul, hexp_poly, hc_eq, hsq0, hεL_pos]
  set ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  have hκ_shift : Λ / ((m : ℝ) * ρ') ≤ (1 / 10) * ε' * (1 / 2) * α := by
    have hrhs : (1 / 10 : ℝ) * ε' * (1 / 2) * α = κ_max_g3_5 ε := by
      dsimp [ε', α, α_g3_5]; unfold κ_max_g3_5
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_one,
          ← Real.sqrt_eq_rpow, Real.sqrt_div hε0.le]
      field_simp [Real.sqrt_pos.mpr hLpos]; ring
    rw [hrhs]; exact hκ_cap
  rcases decoupled_peeling_shift_removal_two_floor hm_ge2 (adjMat G') (adjMat_symm G')
      (adjMat_le_one G') Λ ε' α η_stop C_init 0.74 0.85 c_halt (1 / 2) ρ'
      hspec.1 hspec.2 hε'_pos hα_pos hη_pos hbudget hρ'_pos (by norm_num) (by norm_num)
      (by rw [le_div_iff₀ (by linarith)]; dsimp [ε']; linarith)
      hinit hfloor_mid hfloor_act hfloor_halt hcontra hκ_shift with
    ⟨w, d_min, hw_box, hw_sum, hd_cdeg, hd_le_αm, hreg_w⟩
  have hd_pos : 0 < d_min := lt_trans (by positivity) hd_cdeg
  have hd_le_W : d_min ≤ ∑ i : Fin m, w i := by rw [hw_sum]; exact hd_le_αm
  have hreg_w' : ∀ v : Fin m, 0 < w v →
      d_min ≤ matVec (adjMat G') w v ∧ matVec (adjMat G') w v ≤ (1 + 11 / 20 * ε) * d_min := by
    intro v hv
    have h := hreg_w v hv
    have h11 : 1 + (11 / 10 : ℝ) * ε' = 1 + 11 / 20 * ε := by dsimp [ε']; ring
    rwa [h11] at h
  have hd_lb : (1 / 2) * α * (((m : ℝ) - 1) * p') < d_min := by
    have : (1 / 2) * α * ρ' * (m : ℝ) = (1 / 2) * α * (((m : ℝ) - 1) * p') := by
      rw [← hmρ'_eq]; ring
    linarith only [hd_cdeg, this]
  have hconc := g3_5_conc_check hε0 hε1 hm1_pos hp'_pos hd_lb hround
  rcases lemma3_3_bernoulli_rounding_general hmn G' hε0 hε1 w hw_box d_min hd_pos hd_le_W
      hreg_w' hconc with ⟨R, hR_reg, hR_pos, hR_card⟩
  refine ⟨R, hR_reg, hR_pos, ?_⟩
  rw [hw_sum] at hR_card
  have h78 : (7 / 8 : ℝ) ≤ 1 - ε / 8 := by linarith only [hε1]
  have h14 : (1 / 14 : ℝ) * Real.sqrt (ε / L) < (7 / 8) * α := by
    dsimp [α, α_g3_5]
    have hpos : 0 < Real.sqrt (ε / L) := Real.sqrt_pos.mpr (div_pos hε0 hLpos)
    linarith only [hpos]
  have ha := mul_lt_mul_of_pos_right h14 hm_r
  have hb := mul_le_mul_of_nonneg_right h78 (mul_pos hα_pos hm_r).le
  have hassoc1 : (7 / 8 : ℝ) * α * (m : ℝ) = (7 / 8 : ℝ) * (α * (m : ℝ)) := by ring
  have hassoc2 : (1 - ε / 8) * α * (m : ℝ) = (1 - ε / 8) * (α * (m : ℝ)) := by ring
  linarith only [hR_card, ha, hb, hassoc1, hassoc2]

/-- **Theorem 1(3b) (`G3-5` Dense Non-Asymptotic Corollary).** -/
theorem theorem_g3_5_dense_nonasymptotic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {ε p Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p)
    (hspec : CenteredSpectralCap (adjMat G) Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm0 : m0_g3_5 ε ≤ p ^ E_g3_5 ε * (n : ℝ))
    (hΛ : Λ ≤ κ_max_g3_5 ε * (p ^ E_g3_5 ε * (n : ℝ) - 1))
    (hround : (4610 * Real.sqrt (L_eps ε) / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) ≤
      p ^ E_g3_5 ε * (n : ℝ) - 1) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      (1 / 14 : ℝ) * Real.sqrt (ε / L_eps ε) * p ^ E_g3_5 ε * (n : ℝ) < (R.card : ℝ) := by
  have hE1 : 1 ≤ E_g3_5 ε := by unfold E_g3_5; rw [le_div_iff₀ hε0]; linarith
  rcases lemma_p3_2_adaptive_density_increment G hn hp0 hE1 hdG with
    ⟨U, _, hpU, _, hm_ge_mlb, _, hprod_m1, hacU⟩
  have hU_le_n : U.card ≤ n := by
    have := Finset.card_le_univ U; rwa [Fintype.card_fin] at this
  let G' := inducedFinGraph G U
  have hspec' : CenteredSpectralCap (adjMat G') Λ := lemma1_1_graph_interlacing G Λ hspec U
  have hp'_eq : combDensity G' Finset.univ = combDensity G U := combDensity_inducedFinGraph G U
  have hΛ' : Λ ≤ κ_max_g3_5 ε * (((U.card : ℝ) - 1) * combDensity G' Finset.univ) := by
    rw [hp'_eq]
    have hκ0 : 0 ≤ κ_max_g3_5 ε := by unfold κ_max_g3_5; positivity
    exact le_trans hΛ (mul_le_mul_of_nonneg_left hprod_m1 hκ0)
  have hround' : (4610 * Real.sqrt (L_eps ε) / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) ≤
      ((U.card : ℝ) - 1) * combDensity G' Finset.univ := by
    rw [hp'_eq]; exact le_trans hround hprod_m1
  rcases theorem_g3_5_zero_increment_core hU_le_n G' hε0 hε1 le_rfl hspec'
      (le_trans hm0 hm_ge_mlb) (by rw [hp'_eq]; linarith)
      (hasAllScaleCap_inducedFinGraph G hacU) hΛ' hround' with
    ⟨R', hR'_reg, hR'_pos, hR'_card⟩
  refine ⟨liftSubset U R', isNearlyRegular_liftSubset G U R' (1 + ε) hR'_reg,
    hasPosMinDeg_liftSubset G U R' hR'_pos, ?_⟩
  rw [liftSubset_card]
  have hmul := mul_le_mul_of_nonneg_left hm_ge_mlb
    (by positivity : 0 ≤ (1 / 14 : ℝ) * Real.sqrt (ε / L_eps ε))
  linarith

/-- Helper: pure real numeric inequalities for `theorem_g3_5_sparse_unconditional`. -/
lemma g3_5_sparse_numeric {n : ℕ} {ε β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hn1 : n1_g3_5 ε β ≤ (n : ℝ)) :
    let a : ℝ := 3 * β * ε / 960
    let a' : ℝ := β * ε / 360
    let p_0 : ℝ := (n : ℝ) ^ (-a)
    2 ≤ n ∧
    (0 : ℝ) < p_0 ∧
    (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ∧
    m0_g3_5 ε ≤ p_0 ^ E_g3_5 ε * (n : ℝ) ∧
    (n : ℝ) ^ (1 - β) ≤ κ_max_g3_5 ε * (p_0 ^ E_g3_5 ε * (n : ℝ) - 1) ∧
    (4610 * Real.sqrt (L_eps ε) / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) ≤
      p_0 ^ E_g3_5 ε * (n : ℝ) - 1 ∧
    (n : ℝ) ^ a' ≤ (1 / 14 : ℝ) * Real.sqrt (ε / L_eps ε) * p_0 ^ E_g3_5 ε * (n : ℝ) := by
  intro a a' p_0
  set L : ℝ := L_eps ε
  have hL1 : 1 ≤ L := L_eps_ge_one hε0 hε1
  have hLpos : 0 < L := by linarith
  have hsqL1 : (1 : ℝ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hLpos.le, one_pow]; exact hL1
  have hεL1 : ε * L ≤ 1 := ε_mul_L_eps_le_one hε0
  have hεL_pos : 0 < ε * L := mul_pos hε0 hLpos
  set M5 : ℝ := M5_g3_5 ε β
  have hε52_le1 : ε ^ ((5 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  have hβε52_le1 : β * ε ^ ((5 : ℝ) / 2) ≤ 1 := mul_le_one₀ hβ1 (by positivity) hε52_le1
  have hM5_ge : (36880 : ℝ) ≤ M5 := by
    dsimp [M5, M5_g3_5]; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlog6M5_ge : (12 : ℝ) < Real.log (6 * M5) := by
    have h1 : (6 * 36880 : ℝ) ≤ 6 * M5 := by linarith
    have h2 := Real.log_le_log (by norm_num) h1
    have h3 : (12 : ℝ) < Real.log (6 * 36880 : ℝ) := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have he12 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he12]
      have ha : Real.exp 1 ^ 12 < (30 / 11 : ℝ) ^ 12 :=
        pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
      have hb : (30 / 11 : ℝ) ^ 12 < 6 * 36880 := by norm_num
      linarith
    linarith
  set x0 : ℝ := 2 * M5 * Real.log (6 * M5)
  have hx0_pos : 0 < x0 := by dsimp [x0]; positivity
  set x : ℝ := (n : ℝ) ^ (β / 4)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0_pos _) hn1
  have hx_ge : x0 ≤ x := by
    dsimp [x]
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0_pos _).le hn1 (by positivity : 0 ≤ β / 4)
    rw [← Real.rpow_mul hx0_pos.le, show 4 / β * (β / 4) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have hx_ge_24M5 : 24 * M5 ≤ x := by dsimp [x0] at hx_ge; nlinarith
  have hx_ge_885k : 885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) ≤ x := by
    dsimp [M5, M5_g3_5] at hx_ge_24M5
    have hnum : (885000 : ℝ) * Real.sqrt L ≤ 24 * 36880 * Real.sqrt L := by nlinarith
    have h1 : 885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) ≤
        24 * (36880 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2))) := by
      rw [show 24 * (36880 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2))) =
        24 * 36880 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) by ring]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    linarith only [h1, hx_ge_24M5]
  have hx_gt_885k : (885000 : ℝ) < x := by
    have h1 : (885120 : ℝ) ≤ 24 * M5 := by
      have : (885120 : ℝ) = 24 * 36880 := by norm_num
      linarith only [hM5_ge, this]
    linarith only [h1, hx_ge_24M5]
  have hx_le_n : x ≤ (n : ℝ) := by
    have hng1 : (1 : ℝ) < (n : ℝ) := by
      by_contra hle; push Not at hle
      linarith [Real.rpow_le_one hn_pos.le hle (by positivity : 0 ≤ β / 4)]
    calc x = (n : ℝ) ^ (β / 4) := rfl
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hng1.le (by linarith)
      _ = (n : ℝ) := Real.rpow_one _
  have hn_gt_885k : (885000 : ℝ) < (n : ℝ) := by linarith only [hx_gt_885k, hx_le_n]
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith only [hn_gt_885k] : (2 : ℝ) ≤ (n : ℝ))
  have hlog_n : Real.log (n : ℝ) = (4 / β) * Real.log x := by
    dsimp [x]; rw [Real.log_rpow hn_pos]; field_simp
  have hp0_pos : 0 < p_0 := Real.rpow_pos_of_pos hn_pos _
  have hε52_eq : ε ^ ((5 : ℝ) / 2) = ε ^ 2 * Real.sqrt ε := by
    rw [show ((5 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_two,
        Real.sqrt_eq_rpow]
  have hε32_eq : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_one,
        Real.sqrt_eq_rpow]
  have hna'_le : (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) := by
    have hcase1 : 1 + (n : ℝ) ^ (-(1 - a)) ≤ (n : ℝ) ^ (a - a') := by
      have hlin : 1 + (a - a') * Real.log (n : ℝ) ≤ (n : ℝ) ^ (a - a') := by
        rw [Real.rpow_def_of_pos hn_pos]
        have h1 := Real.add_one_le_exp (Real.log (n : ℝ) * (a - a'))
        have h2 : Real.log (n : ℝ) * (a - a') = (a - a') * Real.log (n : ℝ) := mul_comm _ _
        linarith only [h1, h2]
      have ha_diff : a - a' = β * ε / 2880 := by dsimp [a, a']; ring
      have h1a : (1 / 4 : ℝ) ≤ 1 - a := by
        have hβε : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1
        dsimp [a]; linarith only [hβε]
      have hlogx_ge : (1 : ℝ) < Real.log x := by
        have hlt : Real.exp 1 < x := by linarith only [exp_one_lt_30_div_11, hx_gt_885k]
        have h := Real.log_lt_log (Real.exp_pos 1) hlt; rwa [Real.log_exp] at h
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn_gt_885k]
      have hn1a_ge : x ≤ (n : ℝ) ^ (1 - a) := by
        calc x = (n : ℝ) ^ (β / 4) := rfl
          _ ≤ (n : ℝ) ^ (1 - a) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1, h1a])
      have hprod_gt1 : 1 < (n : ℝ) ^ (1 - a) * ((a - a') * Real.log (n : ℝ)) := by
        rw [ha_diff, hlog_n]
        have hsimp : β * ε / 2880 * (4 / β * Real.log x) = ε / 720 * Real.log x := by field_simp; ring
        rw [hsimp]
        have hxε : 885000 ≤ x * ε := by
          have h1 : 885000 / ε ≤ 885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) := by
            rw [div_le_div_iff₀ hε0 (by positivity)]
            have hβε32 : β * ε ^ ((3 : ℝ) / 2) ≤ 1 :=
              mul_le_one₀ hβ1 (Real.rpow_pos_of_pos hε0 _).le (Real.rpow_le_one hε0.le hε1 (by norm_num))
            have hpow : β * ε ^ ((5 : ℝ) / 2) = β * ε ^ ((3 : ℝ) / 2) * ε := by
              rw [hε52_eq, hε32_eq]; ring
            rw [hpow]
            have hstep1 : 885000 * (β * ε ^ ((3 : ℝ) / 2) * ε) ≤ 885000 * ε := by
              have := mul_le_mul_of_nonneg_right hβε32 hε0.le; linarith only [this]
            have hstep2 : 885000 * ε ≤ 885000 * Real.sqrt L * ε := by
              have := mul_le_mul_of_nonneg_right hsqL1 hε0.le; linarith only [this]
            linarith only [hstep1, hstep2]
          exact (div_le_iff₀ hε0).mp (le_trans h1 hx_ge_885k)
        have hmul1 : 885000 / 720 ≤ x * (ε / 720) := by linarith only [hxε]
        have hmul2 : x * (ε / 720) ≤ (n : ℝ) ^ (1 - a) * (ε / 720 * Real.log x) := by
          have hstep1 : x * (ε / 720) ≤ x * (ε / 720 * Real.log x) := by
            have hεlog : ε / 720 ≤ ε / 720 * Real.log x := by
              have := mul_le_mul_of_nonneg_left hlogx_ge.le (by positivity : 0 ≤ ε / 720)
              linarith only [this]
            exact mul_le_mul_of_nonneg_left hεlog (by linarith only [hx_gt_885k])
          exact le_trans hstep1 (mul_le_mul_of_nonneg_right hn1a_ge (by positivity))
        linarith only [hmul1, hmul2]
      have hinv : (n : ℝ) ^ (-(1 - a)) < (a - a') * Real.log (n : ℝ) := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div, div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        linarith only [hprod_gt1]
      linarith only [hlin, hinv]
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hcase1 (Real.rpow_pos_of_pos hn_pos (1 - a + a')).le
    have hlhs : (1 + (n : ℝ) ^ (-(1 - a))) * (n : ℝ) ^ (1 - a + a') =
        (n : ℝ) ^ a' * ((n : ℝ) ^ (1 - a) + 1) := by
      rw [add_mul, one_mul, ← Real.rpow_add hn_pos]
      rw [show -(1 - a) + (1 - a + a') = a' by ring,
          show (n : ℝ) ^ (1 - a + a') = (n : ℝ) ^ a' * (n : ℝ) ^ (1 - a) by
            rw [← Real.rpow_add hn_pos]; congr 1; ring]
      ring
    have hrhs : (n : ℝ) ^ (a - a') * (n : ℝ) ^ (1 - a + a') = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, show a - a' + (1 - a + a') = 1 by ring, Real.rpow_one]
    linarith only [hmul, hlhs, hrhs]
  have hmlb_eq : p_0 ^ E_g3_5 ε * (n : ℝ) = (n : ℝ) ^ (1 - 3 / 4 * β) := by
    dsimp [p_0]; unfold E_g3_5; rw [← Real.rpow_mul hn_pos.le]
    have hexp : -a * (240 / ε) = -(3 / 4 * β) := by dsimp [a]; field_simp; ring
    rw [hexp]
    conv_lhs => rw [show (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) =
      (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hmlb_ge_x : x ≤ p_0 ^ E_g3_5 ε * (n : ℝ) := by
    rw [hmlb_eq]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_gt_885k]) (by linarith only [hβ1])
  have hm0_le : m0_g3_5 ε ≤ p_0 ^ E_g3_5 ε * (n : ℝ) := by
    have hlog_ub : Real.log (2400 * L / ε) ≤ 10 * L := by
      rw [show 2400 * L / ε = 2400 * L * (1 / ε) by ring,
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) hLpos.ne']
      have h1 : Real.log 2400 ≤ 8 := by
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
        have he8 : (271 / 100 : ℝ) ^ 8 < Real.exp 8 := by
          rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
        have hnum : (2400 : ℝ) < (271 / 100 : ℝ) ^ 8 := by norm_num
        linarith only [he8, hnum]
      have h2 : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hLpos
      have h3 : Real.log (1 / ε) = L - 1 := by dsimp [L, L_eps]; ring
      linarith only [h1, h2, h3, hL1]
    have hm0_ub : m0_g3_5 ε ≤ 11520 * L ^ 2 / ε := by
      unfold m0_g3_5
      change 1152 * L / ε * Real.log (2400 * L / ε) ≤ 11520 * L ^ 2 / ε
      have h1 := mul_le_mul_of_nonneg_left hlog_ub (by positivity : 0 ≤ 1152 * L / ε)
      have h2 : 1152 * L / ε * (10 * L) = 11520 * L ^ 2 / ε := by ring
      linarith only [h1, h2]
    have hL32 : L ^ 2 / ε ≤ Real.sqrt L / ε ^ ((5 : ℝ) / 2) := by
      rw [div_le_div_iff₀ hε0 (Real.rpow_pos_of_pos hε0 _)]
      have hεL3 : ε ^ ((3 : ℝ) / 2) * L ^ 2 ≤ Real.sqrt L := by
        have h1 : (ε * L) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hεL_pos.le hεL1 (by norm_num)
        rw [Real.mul_rpow hε0.le hLpos.le] at h1
        have hL2 : L ^ 2 = L ^ ((3 : ℝ) / 2) * Real.sqrt L := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hLpos]; norm_num
        rw [hL2]
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.sqrt_pos.mpr hLpos).le
        have hassoc : ε ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) * Real.sqrt L) =
            ε ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) * Real.sqrt L := by ring
        linarith only [hmul, hassoc]
      have h52 : ε ^ ((5 : ℝ) / 2) = ε * ε ^ ((3 : ℝ) / 2) := by rw [hε52_eq, hε32_eq]; ring
      rw [h52]
      have hmul := mul_le_mul_of_nonneg_right hεL3 hε0.le
      have hl : L ^ 2 * (ε * ε ^ ((3 : ℝ) / 2)) = ε ^ ((3 : ℝ) / 2) * L ^ 2 * ε := by ring
      linarith only [hmul, hl]
    have h885 : 11520 * L ^ 2 / ε ≤ 885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) := by
      have h1 : 11520 * L ^ 2 / ε ≤ 11520 * Real.sqrt L / ε ^ ((5 : ℝ) / 2) := by
        have hm := mul_le_mul_of_nonneg_left hL32 (by norm_num : (0 : ℝ) ≤ 11520)
        have ha : 11520 * (L ^ 2 / ε) = 11520 * L ^ 2 / ε := by ring
        have hb : 11520 * (Real.sqrt L / ε ^ ((5 : ℝ) / 2)) =
            11520 * Real.sqrt L / ε ^ ((5 : ℝ) / 2) := by ring
        linarith only [hm, ha, hb]
      have h2 : 11520 * Real.sqrt L / ε ^ ((5 : ℝ) / 2) ≤
          885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hε0 _) (by positivity)]
        have hfac : 0 < Real.sqrt L * ε ^ ((5 : ℝ) / 2) :=
          mul_pos (Real.sqrt_pos.mpr hLpos) (Real.rpow_pos_of_pos hε0 _)
        have hmul := mul_le_mul_of_nonneg_right (by linarith only [hβ1] : (11520 : ℝ) * β ≤ 885000) hfac.le
        have hl : 11520 * Real.sqrt L * (β * ε ^ ((5 : ℝ) / 2)) =
            (11520 * β) * (Real.sqrt L * ε ^ ((5 : ℝ) / 2)) := by ring
        have hr : 885000 * Real.sqrt L * ε ^ ((5 : ℝ) / 2) =
            885000 * (Real.sqrt L * ε ^ ((5 : ℝ) / 2)) := by ring
        linarith only [hmul, hl, hr]
      linarith only [h1, h2]
    linarith only [hm0_ub, h885, hx_ge_885k, hmlb_ge_x]
  have hmlb_m1 : x / 2 ≤ p_0 ^ E_g3_5 ε * (n : ℝ) - 1 := by linarith only [hmlb_ge_x, hx_gt_885k]
  have hΛ_ok : (n : ℝ) ^ (1 - β) ≤ κ_max_g3_5 ε * (p_0 ^ E_g3_5 ε * (n : ℝ) - 1) := by
    have h1 : (n : ℝ) ^ (1 - β) * x = p_0 ^ E_g3_5 ε * (n : ℝ) := by
      rw [hmlb_eq]; dsimp [x]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h2 : (n : ℝ) ^ (1 - β) ≤ (2 / x) * (p_0 ^ E_g3_5 ε * (n : ℝ) - 1) := by
      rw [show (2 / x) * (p_0 ^ E_g3_5 ε * (n : ℝ) - 1) =
          (2 * (p_0 ^ E_g3_5 ε * (n : ℝ) - 1)) / x by ring, le_div_iff₀ (by linarith only [hx_gt_885k])]
      linarith only [h1, hmlb_ge_x, hx_gt_885k]
    have h2x : 2 / x ≤ κ_max_g3_5 ε := by
      unfold κ_max_g3_5
      rw [div_le_div_iff₀ (by linarith only [hx_gt_885k]) (by positivity)]
      have hprod : 885000 * Real.sqrt L / ε ^ ((3 : ℝ) / 2) ≤ x := by
        have h1 : 885000 * Real.sqrt L / ε ^ ((3 : ℝ) / 2) ≤
            885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hε0 _) (by positivity)]
          have hβ_ε : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1
          have h52 : ε ^ ((5 : ℝ) / 2) = ε * ε ^ ((3 : ℝ) / 2) := by rw [hε52_eq, hε32_eq]; ring
          rw [h52]
          have hfac : 0 < 885000 * Real.sqrt L * ε ^ ((3 : ℝ) / 2) := by positivity
          nlinarith
        linarith only [h1, hx_ge_885k]
      have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos hε0 ((3 : ℝ) / 2))).mp hprod
      nlinarith [Real.sqrt_pos.mpr hLpos]
    exact le_trans h2 (mul_le_mul_of_nonneg_right h2x (by linarith only [hmlb_m1, hx_gt_885k]))
  have hround_ok : (4610 * Real.sqrt L / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) ≤
      p_0 ^ E_g3_5 ε * (n : ℝ) - 1 := by
    have hinv := claim_x_div_log_3x (by linarith only [hM5_ge] : 1 ≤ M5) hx_ge
    have hM5_log : M5 * Real.log (3 * x) < x :=
      (lt_div_iff₀ (Real.log_pos (by linarith only [hx_gt_885k]))).mp hinv
    have hlog_2n : Real.log (2 * (n : ℝ) + 1) < (4 / β) * Real.log (3 * x) := by
      have hlt1 : Real.log (2 * (n : ℝ) + 1) < Real.log (3 * (n : ℝ)) :=
        Real.log_lt_log (by linarith only [hn_gt_885k]) (by linarith only [hn_gt_885k])
      have hmul3 : Real.log (3 * (n : ℝ)) = Real.log 3 + Real.log (n : ℝ) :=
        Real.log_mul (by norm_num) hn_pos.ne'
      have hmul3x : Real.log (3 * x) = Real.log 3 + Real.log x :=
        Real.log_mul (by norm_num) (by linarith only [hx_gt_885k])
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h4b : (1 : ℝ) < 4 / β := by rw [one_lt_div hβ0]; linarith only [hβ1]
      have h3_lt : Real.log 3 + (4 / β) * Real.log x < (4 / β) * (Real.log 3 + Real.log x) := by
        have := mul_lt_mul_of_pos_right h4b hlog3_pos; linarith only [this]
      rw [hmul3, hlog_n] at hlt1; rw [hmul3x]; linarith only [hlt1, h3_lt]
    have heq : (4610 * Real.sqrt L / ε ^ ((5 : ℝ) / 2)) * ((4 / β) * Real.log (3 * x)) =
        (M5 / 2) * Real.log (3 * x) := by dsimp [M5, M5_g3_5]; field_simp; ring
    have h1 : (4610 * Real.sqrt L / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) <
        (M5 / 2) * Real.log (3 * x) := by
      rw [← heq]; exact mul_lt_mul_of_pos_left hlog_2n (by positivity)
    linarith only [h1, hM5_log, hmlb_m1]
  have hbeat : (n : ℝ) ^ a' ≤ (1 / 14 : ℝ) * Real.sqrt (ε / L) * p_0 ^ E_g3_5 ε * (n : ℝ) := by
    rw [mul_assoc ((1 / 14 : ℝ) * Real.sqrt (ε / L)), hmlb_eq]
    have ha'_le : a' ≤ 1 / 360 := by
      dsimp [a']; have h1 : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1; linarith only [h1]
    have hexp_ge : (1 / 8 : ℝ) ≤ 1 - 3 / 4 * β - a' := by linarith only [hβ1, ha'_le]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn_gt_885k]
    have hx_le_n14 : x ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1])
    have hsq_x : Real.sqrt x ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := by
      calc Real.sqrt x ≤ Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt hx_le_n14
        _ = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        _ = (n : ℝ) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge
    have h14_le : 14 * Real.sqrt (L / ε) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) (by linarith only [hx_gt_885k]), mul_pow,
          Real.sq_sqrt (by positivity)]
      have h196 : 196 * (L / ε) ≤ 885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) := by
        rw [show 196 * (L / ε) = 196 * L / ε by ring, div_le_div_iff₀ hε0 (by positivity)]
        have hL_sq : L * (β * ε ^ ((5 : ℝ) / 2)) ≤ Real.sqrt L * ε := by
          have h2 : ε ^ ((3 : ℝ) / 2) * L ≤ Real.sqrt L := by
            rw [hε32_eq]
            have hsqε : Real.sqrt ε ≤ 1 := by
              calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
                _ = 1 := Real.sqrt_one
            have hstep : ε * Real.sqrt ε * L = (ε * L) * Real.sqrt ε := by ring
            rw [hstep]
            have hprod : (ε * L) * Real.sqrt ε ≤ 1 := mul_le_one₀ hεL1 (Real.sqrt_nonneg _) hsqε
            linarith only [hprod, hsqL1]
          have h52 : ε ^ ((5 : ℝ) / 2) = ε * ε ^ ((3 : ℝ) / 2) := by rw [hε52_eq, hε32_eq]; ring
          rw [h52]
          have hmul := mul_le_mul_of_nonneg_right h2 hε0.le
          have hβ_mul := mul_le_mul_of_nonneg_right hβ1
            (mul_pos hLpos (mul_pos hε0 (Real.rpow_pos_of_pos hε0 ((3 : ℝ) / 2)))).le
          have hl : L * (β * (ε * ε ^ ((3 : ℝ) / 2))) = β * (L * (ε * ε ^ ((3 : ℝ) / 2))) := by ring
          have hr : L * (ε * ε ^ ((3 : ℝ) / 2)) = ε ^ ((3 : ℝ) / 2) * L * ε := by ring
          linarith only [hmul, hβ_mul, hl, hr]
        have hfac : 0 < Real.sqrt L * ε := mul_pos (Real.sqrt_pos.mpr hLpos) hε0
        linarith only [hL_sq, hfac]
      linarith only [h196, hx_ge_885k]
    have hmul := mul_le_mul_of_nonneg_right (le_trans h14_le hsq_x) (Real.rpow_pos_of_pos hn_pos a').le
    rw [← Real.rpow_add hn_pos, show 1 - 3 / 4 * β - a' + a' = 1 - 3 / 4 * β by ring] at hmul
    have h14_mul := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (1 / 14 : ℝ) * Real.sqrt (ε / L))
    have hcancel : (1 / 14 : ℝ) * Real.sqrt (ε / L) * (14 * Real.sqrt (L / ε)) = 1 := by
      rw [Real.sqrt_div hε0.le, Real.sqrt_div hLpos.le]
      field_simp [Real.sqrt_pos.mpr hε0, Real.sqrt_pos.mpr hLpos]
    have hlhs : (1 / 14 : ℝ) * Real.sqrt (ε / L) * (14 * Real.sqrt (L / ε) * (n : ℝ) ^ a') =
        (n : ℝ) ^ a' := by rw [← mul_assoc, hcancel, one_mul]
    linarith only [h14_mul, hlhs]
  exact ⟨hn2, hp0_pos, hna'_le, hm0_le, hΛ_ok, hround_ok, hbeat⟩

/-- **Theorem 1(3b) (`G3-5` Sparse Unconditional Corollary — Zero `ln(1/ε)` in Exponent).** -/
theorem theorem_g3_5_sparse_unconditional {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_g3_5 ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (β * ε / 360) ≤ (R.card : ℝ) := by
  rcases g3_5_sparse_numeric hε0 hε1 hβ0 hβ1 hn1 with
    ⟨hn2, hp0_pos, hna'_le, hm0_le, hΛ_ok, hround_ok, hbeat⟩
  set a : ℝ := 3 * β * ε / 960
  set p_0 : ℝ := (n : ℝ) ^ (-a)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hsparse : combDensity G Finset.univ < p_0
  · rcases turan_indep_set G hn2 with ⟨I, hI_ind, hI_turan⟩
    have hd0 := combDensity_nonneg G Finset.univ (by simpa using hn2)
    have hden_pos : 0 < ((n : ℝ) - 1) * combDensity G Finset.univ + 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hden_lt : ((n : ℝ) - 1) * combDensity G Finset.univ + 1 < (n : ℝ) ^ (1 - a) + 1 := by
      have h1 : ((n : ℝ) - 1) * combDensity G Finset.univ < (n : ℝ) * p_0 := by
        nlinarith [mul_lt_mul_of_pos_left hsparse hn_pos]
      have h2 : (n : ℝ) * p_0 = (n : ℝ) ^ (1 - a) := by
        dsimp [p_0]; rw [show 1 - a = 1 + (-a) by ring, Real.rpow_add hn_pos, Real.rpow_one]
      linarith
    have hturan_gt : (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ≤ (I.card : ℝ) :=
      le_trans (div_le_div_of_nonneg_left hn_pos.le hden_pos hden_lt.le) hI_turan
    exact ⟨I, isNearlyRegular_of_isIndepSet G I (1 + ε) hI_ind, le_trans hna'_le hturan_gt⟩
  · push Not at hsparse
    rcases theorem_g3_5_dense_nonasymptotic G hn2 hε0 hε1 hp0_pos hspec hsparse
        hm0_le hΛ_ok hround_ok with ⟨R, hR_reg, _, hR_card⟩
    exact ⟨R, hR_reg, by linarith only [hR_card, hbeat]⟩

end Theorem1_3b_G3_5

/-! ## Section 4: Exact `F3` Core (`C_sp(ε)` Baseline — Shared by Thm 2(2.2) & Thm 3(2B)) -/

section F3Core

/-- Exact `F3` density-increment exponent `C_sp(ε) = ln(12√2 / √ε) / ln(1 + 3ε/128)`. -/
noncomputable def C_sp (ε : ℝ) : ℝ :=
  Real.log (12 * Real.sqrt 2 / Real.sqrt ε) / Real.log (1 + 3 / 128 * ε)

/-- Exact `F3` Bernoulli cap floor `m_0^{F3}(ε) = (864 / ε) ln(175 / ε)`. -/
noncomputable def m0_F3 (ε : ℝ) : ℝ :=
  864 / ε * Real.log (175 / ε)

/-- Exact `F3` sparse exponent `a'(ε, β) = 2 β / (3 C_sp(ε))`. -/
noncomputable def a_prime_F3 (ε β : ℝ) : ℝ :=
  2 * β / (3 * C_sp ε)

/-- Exact `F3` sparse threshold `n_1^{F3}(ε, β) = (52160/(β ε^{5/2}) ln(156480/(β ε^{5/2})))^{4/β}`. -/
noncomputable def n1_F3 (ε β : ℝ) : ℝ :=
  (52160 / (β * ε ^ ((5 : ℝ) / 2)) * Real.log (156480 / (β * ε ^ ((5 : ℝ) / 2)))) ^ (4 / β)

/-- Universal bounds on `C_sp(ε)` for all `ε ∈ (0, 1]`:
`120.8 / ε < C_sp(ε) < 44 ln(17 / √ε) / ε`. -/
theorem C_sp_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    120.8 / ε < C_sp ε ∧ C_sp ε < 44 * Real.log (17 / Real.sqrt ε) / ε := by
  have hsq2_hi : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqε_le1 : Real.sqrt ε ≤ 1 := by
    calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
      _ = 1 := Real.sqrt_one
  have hden_pos : 0 < Real.log (1 + 3 / 128 * ε) := Real.log_pos (by linarith)
  have hden_lt : Real.log (1 + 3 / 128 * ε) < 3 / 128 * ε := by
    linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + 3 / 128 * ε) (by linarith)]
  have hden_ge : 3 / 131 * ε ≤ Real.log (1 + 3 / 128 * ε) := by
    have h1 := div_one_add_le_log_one_add (by positivity : 0 < 3 / 128 * ε)
    have h2 : 3 / 131 * ε ≤ (3 / 128 * ε) / (1 + 3 / 128 * ε) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  constructor
  · unfold C_sp
    rw [div_lt_div_iff₀ hε0 hden_pos]
    have hnum_ge : Real.log (12 * Real.sqrt 2) ≤ Real.log (12 * Real.sqrt 2 / Real.sqrt ε) :=
      Real.log_le_log (by positivity)
        (by rw [le_div_iff₀ (Real.sqrt_pos.mpr hε0)]
            nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
    have h453 := log_12sqrt2_gt_453_div_160
    nlinarith
  · unfold C_sp
    rw [div_lt_div_iff₀ hden_pos hε0]
    have hnum_lt : Real.log (12 * Real.sqrt 2 / Real.sqrt ε) < Real.log (17 / Real.sqrt ε) :=
      Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr hε0))
    have hlog17_pos : 0 < Real.log (17 / Real.sqrt ε) :=
      Real.log_pos (by rw [one_lt_div (Real.sqrt_pos.mpr hε0)]; linarith)
    nlinarith

/-- Universal lower bound `4462 < m0_F3 ε` for all `ε ∈ (0, 1]`. -/
lemma m0_F3_gt_4462 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    4462 < m0_F3 ε := by
  unfold m0_F3
  have h1 : (864 : ℝ) ≤ 864 / ε := by rw [le_div_iff₀ hε0]; linarith
  have h2 : Real.log 175 ≤ Real.log (175 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have h3 := log_175_gt_439_div_85
  nlinarith

/-- Analytic Bernoulli tail bound for `F3`: `m ≥ m0_F3 ε → (m^2/8) exp(-ε m / 144) ≤ ε / 128`. -/
lemma f3_bernoulli_tail {ε m_r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hm : m0_F3 ε ≤ m_r) :
    ((1 / (12 * Real.sqrt 2) * Real.sqrt ε) / (1 / (6 * Real.sqrt 2) * Real.sqrt ε)) ^ 2 *
      (m_r ^ 2 / 2) *
      Real.exp (-2 * (1 / (6 * Real.sqrt 2) * Real.sqrt ε -
        1 / (12 * Real.sqrt 2) * Real.sqrt ε) ^ 2 * m_r) ≤ ε / 128 := by
  have hm_pos : 0 < m_r := lt_of_lt_of_le (by linarith [m0_F3_gt_4462 hε0 hε1]) hm
  have hratio : (1 / (12 * Real.sqrt 2) * Real.sqrt ε) / (1 / (6 * Real.sqrt 2) * Real.sqrt ε) =
      1 / 2 := by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (Real.sqrt_pos.mpr hε0).ne']
    ring
  have hdiff : -2 * (1 / (6 * Real.sqrt 2) * Real.sqrt ε -
      1 / (12 * Real.sqrt 2) * Real.sqrt ε) ^ 2 * m_r = -(ε / 144) * m_r := by
    have hsub : 1 / (6 * Real.sqrt 2) * Real.sqrt ε - 1 / (12 * Real.sqrt 2) * Real.sqrt ε =
        Real.sqrt ε / (12 * Real.sqrt 2) := by ring
    rw [hsub, div_pow, mul_pow, Real.sq_sqrt hε0.le, Real.sq_sqrt (by norm_num)]
    ring
  rw [hratio, hdiff]
  set C : ℝ := 864 / ε
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set t : ℝ := m_r / C
  have ht_pos : 0 < t := div_pos hm_pos hC_pos
  have ht_ge : Real.log (175 / ε) ≤ t := by
    dsimp [t, C]; unfold m0_F3 at hm; rw [le_div_iff₀ (by positivity)]; linarith
  have hlog_m : Real.log m_r = Real.log C + Real.log t := by
    rw [show m_r = C * t by dsimp [t]; field_simp [hC_pos.ne'],
        Real.log_mul hC_pos.ne' ht_pos.ne']
  have h6t : (ε / 144) * m_r = 6 * t := by dsimp [t, C]; field_simp [hε0.ne']; ring
  have hlog_ineq : Real.log (16 / ε) < (ε / 144) * m_r - 2 * Real.log m_r := by
    rw [h6t, hlog_m]
    have hsplit : 6 * t - 2 * (Real.log C + Real.log t) =
        5 * t + (t - 2 * Real.log t) - 2 * Real.log C := by ring
    rw [hsplit]
    have h1 := sub_two_log_ge ht_pos
    have hlog175 : Real.log (175 / ε) = Real.log 175 + Real.log (1 / ε) := by
      rw [show 175 / ε = 175 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlogC : Real.log C = Real.log 864 + Real.log (1 / ε) := by
      dsimp [C]; rw [show 864 / ε = 864 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog16 : Real.log (16 / ε) = Real.log 16 + Real.log (1 / ε) := by
      rw [show 16 / ε = 16 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog_inv0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
    have hconst : Real.log 16 + 2 * Real.log 2 + 2 * Real.log 864 < 5 * Real.log 175 + 2 := by
      rw [← Real.exp_lt_exp]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
      have h2 : Real.exp (2 * Real.log 2) = 4 := by
        rw [show (2 : ℝ) * Real.log 2 = (2 : ℕ) * Real.log 2 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
      have h864 : Real.exp (2 * Real.log 864) = 864 ^ 2 := by
        rw [show (2 : ℝ) * Real.log 864 = (2 : ℕ) * Real.log 864 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have h175 : Real.exp (5 * Real.log 175) = 175 ^ 5 := by
        rw [show (5 : ℝ) * Real.log 175 = (5 : ℕ) * Real.log 175 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have he2 : (27 / 10 : ℝ) ^ 2 < Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      rw [h2, h864, h175]; nlinarith
    linarith
  have htail_lt : m_r ^ 2 * Real.exp (-(ε / 144) * m_r) < ε / 16 := by
    have hneg : 2 * Real.log m_r - (ε / 144) * m_r < Real.log (ε / 16) := by
      have hinv : Real.log (ε / 16) = -Real.log (16 / ε) := by rw [← Real.log_inv, inv_div]
      linarith
    have hexp := Real.exp_lt_exp.mpr hneg
    rw [Real.exp_log (by positivity), Real.exp_sub,
        show (2 : ℝ) * Real.log m_r = (2 : ℕ) * Real.log m_r by norm_num,
        Real.exp_nat_mul, Real.exp_log hm_pos, div_eq_mul_inv, ← Real.exp_neg,
        show -((ε / 144) * m_r) = -(ε / 144) * m_r by ring] at hexp
    exact hexp
  have hcoef : (1 / 2 : ℝ) ^ 2 * (m_r ^ 2 / 2) = (1 / 8 : ℝ) * m_r ^ 2 := by ring
  rw [hcoef]; linarith

/-- Helper: `exp (-t) ≤ 1 - (3 / 4) * t` on `[0, 1/2]`. -/
lemma exp_neg_le_one_sub_three_quarters {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-t) ≤ 1 - (3 / 4 : ℝ) * t := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos t)]
  have hsum := Real.sum_le_exp_of_nonneg ht0 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    Nat.cast_one, pow_zero, div_one, pow_one, zero_add] at hsum
  have h1t : 0 ≤ 1 - (3 / 4 : ℝ) * t := by linarith
  have hpoly : 1 ≤ (1 - (3 / 4 : ℝ) * t) * (1 + t + t ^ 2 / 2) := by
    have hdiff : (1 - (3 / 4 : ℝ) * t) * (1 + t + t ^ 2 / 2) - 1 =
        t * (1 / 4 - (1 / 4 : ℝ) * t - (3 / 8 : ℝ) * t ^ 2) := by ring
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have hbrack : 0 ≤ 1 / 4 - (1 / 4 : ℝ) * t - (3 / 8 : ℝ) * t ^ 2 := by linarith
    have hnonneg := mul_nonneg ht0 hbrack
    linarith
  have hsum' : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum' h1t
  linarith

/-- Helper: numeric halting-zone lower bound for `F3` peeling. -/
lemma f3_halt_floor_numeric {ε' κ D : ℝ} (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 2)
    (hκ0 : 0 ≤ κ) (hD_pos : 0 < D) (hD_lt_sq : D < (1 / 3 : ℝ) * Real.sqrt ε')
    (hD_lt_c : D < 0.23572) :
    let τ : ℝ := ε' / 16 + Real.sqrt ((ε' / 16) * (1 + ε' / 16))
    1 - 0.54 * ε' - 1.31 * κ < 1 - (D ^ 2 + 2 * D * τ) / (1 - D) ^ 2 - κ / (1 - D) := by
  intro τ
  have hsq2_lo : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hτ_lt : τ < 0.30 * Real.sqrt ε' := by
    have hsq1 : Real.sqrt ((ε' / 16) * (1 + ε' / 16)) < 0.255 * Real.sqrt ε' := by
      have h1 : (ε' / 16) * (1 + ε' / 16) < (0.255 * Real.sqrt ε') ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hε'_pos.le]; nlinarith
      exact (Real.sqrt_lt' (by positivity)).mpr h1
    have hlin : ε' / 16 < 0.045 * Real.sqrt ε' := by
      have hsq : Real.sqrt ε' ≤ 1 / Real.sqrt 2 := by
        calc Real.sqrt ε' ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hε'_le
          _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have h1 : Real.sqrt ε' < 0.71 := by
        have : 1 / Real.sqrt 2 < 0.71 := by rw [div_lt_iff₀ (by positivity)]; linarith
        linarith
      have hsq_id : Real.sqrt ε' * Real.sqrt ε' = ε' := Real.mul_self_sqrt hε'_pos.le
      nlinarith [Real.sqrt_pos.mpr hε'_pos]
    dsimp [τ]; linarith
  have hterm1 : (D ^ 2 + 2 * D * τ) / (1 - D) ^ 2 < 0.54 * ε' := by
    rw [div_lt_iff₀ (sq_pos_of_pos (by linarith))]
    have hsq_id : Real.sqrt ε' ^ 2 = ε' := Real.sq_sqrt hε'_pos.le
    have hD2 : D ^ 2 < (1 / 9 : ℝ) * ε' := by nlinarith
    have h2Dτ : 2 * D * τ < (2 * (1 / 3) * 0.30) * ε' := by
      have hτ0 : 0 ≤ τ := by dsimp [τ]; positivity
      nlinarith
    have hden_lb : (0.5841 : ℝ) < (1 - D) ^ 2 := by nlinarith
    nlinarith
  have hterm2 : κ / (1 - D) ≤ 1.31 * κ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Helper: mid and active zone floors for `F3` peeling. -/
lemma f3_floors_mid_act {m : ℕ} (hm_pos : 0 < m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {ε' α Λ ρ' : ℝ} (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 2)
    (hα_lt : α < 0.11786) (hΛ0 : 0 ≤ Λ)
    (hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, adjMat G' i j) / ((m : ℝ) ^ 2))
    (hρ'_pos : 0 < ρ')
    (hcap : HasFractionalCap (adjMat G') α ((1 + ε' / 16) * ρ'))
    (hκ_05 : Λ / ((m : ℝ) * ρ') ≤ 0.05) :
    (∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) ≤ α + α →
      (0.66 : ℝ) * ρ' < shiftedDensity (adjMat G') Λ S) ∧
    (∀ S : Finset (Fin m), 1 - (S.card : ℝ) / (m : ℝ) < α →
      (0.85 : ℝ) * ρ' < shiftedDensity (adjMat G') Λ S) := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  set κ : ℝ := Λ / ((m : ℝ) * ρ')
  have hκ0 : 0 ≤ κ := div_nonneg hΛ0 (mul_pos hm_r hρ'_pos).le
  constructor
  · intro S hη_le
    have hη_ub : 1 - (S.card : ℝ) / (m : ℝ) ≤ 0.23572 := by linarith only [hη_le, hα_lt]
    have hS_pos : 0 < S.card := by
      have h1 : (0.7 : ℝ) ≤ (S.card : ℝ) / (m : ℝ) := by linarith only [hη_ub]
      have h2 : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) ((le_div_iff₀ hm_r).mp h1)
      exact_mod_cast h2
    have hη0 : 0 ≤ 1 - (S.card : ℝ) / (m : ℝ) := by
      have hle : (S.card : ℝ) ≤ (m : ℝ) := by
        have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
      linarith only [(div_le_one hm_r).mpr hle]
    have hbw2 := lemma2_1_unconditional_closed_form hm_pos (adjMat G') (adjMat_symm G')
      (adjMat_nonneg G') Λ α (ε' / 16) hΛ0 (by positivity) (by linarith only [hα_lt])
      ρ' hρ'_def hρ'_pos hcap S hS_pos (by linarith only [hη_ub])
    have hmono := lemma2_1_closed_form_anti (ε_tilde := ε' / 16) (κ := κ)
      (by positivity) hκ0 hη0 hη_ub (by norm_num)
    have hdiv_κ : κ / (1 - 0.23572) ≤ 0.05 / (1 - 0.23572) :=
      div_le_div_of_nonneg_right hκ_05 (by norm_num)
    have hε32 : ε' / 16 ≤ 1 / 32 := by linarith only [hε'_le]
    have hnum : (0.66 : ℝ) <
        1 - 2 * ((0.23572 : ℝ) / (1 - 0.23572)) ^ 2 -
        (1 / 32 : ℝ) * ((1 + 0.23572) / (1 - 0.23572)) ^ 2 - (0.05 : ℝ) / (1 - 0.23572) := by
      norm_num
    have hsq0 : 0 ≤ ((1 + (0.23572 : ℝ)) / (1 - 0.23572)) ^ 2 := by positivity
    have hε_term : (ε' / 16) * ((1 + (0.23572 : ℝ)) / (1 - 0.23572)) ^ 2 ≤
        (1 / 32 : ℝ) * ((1 + 0.23572) / (1 - 0.23572)) ^ 2 :=
      mul_le_mul_of_nonneg_right hε32 hsq0
    exact (lt_div_iff₀ hρ'_pos).mp (by linarith only [hbw2, hmono, hdiv_κ, hε_term, hnum])
  · intro S hη_lt
    have hη_ub : 1 - (S.card : ℝ) / (m : ℝ) ≤ 0.11786 := by linarith only [hη_lt, hα_lt]
    have hS_pos : 0 < S.card := by
      have h1 : (0.8 : ℝ) ≤ (S.card : ℝ) / (m : ℝ) := by linarith only [hη_ub]
      have h2 : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) ((le_div_iff₀ hm_r).mp h1)
      exact_mod_cast h2
    have hη0 : 0 ≤ 1 - (S.card : ℝ) / (m : ℝ) := by
      have hle : (S.card : ℝ) ≤ (m : ℝ) := by
        have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
      linarith only [(div_le_one hm_r).mpr hle]
    have hbw2 := lemma2_1_unconditional_closed_form hm_pos (adjMat G') (adjMat_symm G')
      (adjMat_nonneg G') Λ α (ε' / 16) hΛ0 (by positivity) (by linarith only [hα_lt])
      ρ' hρ'_def hρ'_pos hcap S hS_pos (by linarith only [hη_ub])
    have hmono := lemma2_1_closed_form_anti (ε_tilde := ε' / 16) (κ := κ)
      (by positivity) hκ0 hη0 hη_ub (by norm_num)
    have hdiv_κ : κ / (1 - 0.11786) ≤ 0.05 / (1 - 0.11786) :=
      div_le_div_of_nonneg_right hκ_05 (by norm_num)
    have hε32 : ε' / 16 ≤ 1 / 32 := by linarith only [hε'_le]
    have hnum : (0.85 : ℝ) <
        1 - 2 * ((0.11786 : ℝ) / (1 - 0.11786)) ^ 2 -
        (1 / 32 : ℝ) * ((1 + 0.11786) / (1 - 0.11786)) ^ 2 - (0.05 : ℝ) / (1 - 0.11786) := by
      norm_num
    have hsq0 : 0 ≤ ((1 + (0.11786 : ℝ)) / (1 - 0.11786)) ^ 2 := by positivity
    have hε_term : (ε' / 16) * ((1 + (0.11786 : ℝ)) / (1 - 0.11786)) ^ 2 ≤
        (1 / 32 : ℝ) * ((1 + 0.11786) / (1 - 0.11786)) ^ 2 :=
      mul_le_mul_of_nonneg_right hε32 hsq0
    exact (lt_div_iff₀ hρ'_pos).mp (by linarith only [hbw2, hmono, hdiv_κ, hε_term, hnum])

/-- Helper: Bernoulli rounding concentration check for `F3`. -/
lemma f3_conc_check {m n : ℕ} {ε p' d_min : ℝ} (hε0 : 0 < ε)
    (hm1_pos : 0 < (m : ℝ) - 1) (hp'_pos : 0 < p')
    (hd_lb : (1 / 2) * (1 / (6 * Real.sqrt 2) * Real.sqrt ε) * (((m : ℝ) - 1) * p') < d_min)
    (hround : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤ ((m : ℝ) - 1) * p') :
    Real.log (2 * (n : ℝ) + 1) < ε ^ 2 / 192 * d_min := by
  have hsq2_hi : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hε52_eq : ε ^ ((5 : ℝ) / 2) = ε ^ 2 * Real.sqrt ε := by
    rw [show ((5 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_two,
        Real.sqrt_eq_rpow]
  have h1 : ε ^ ((5 : ℝ) / 2) / (2304 * Real.sqrt 2) * (((m : ℝ) - 1) * p') <
      ε ^ 2 / 192 * d_min := by
    have hmul := mul_lt_mul_of_pos_left hd_lb (by positivity : 0 < ε ^ 2 / 192)
    have hlhs : ε ^ 2 / 192 * ((1 / 2) * (1 / (6 * Real.sqrt 2) * Real.sqrt ε) * (((m : ℝ) - 1) * p')) =
        ε ^ ((5 : ℝ) / 2) / (2304 * Real.sqrt 2) * (((m : ℝ) - 1) * p') := by
      rw [hε52_eq]; ring
    linarith
  have h2 : ε ^ ((5 : ℝ) / 2) / 3260 * (((m : ℝ) - 1) * p') <
      ε ^ ((5 : ℝ) / 2) / (2304 * Real.sqrt 2) * (((m : ℝ) - 1) * p') := by
    have hcoeff : (1 / 3260 : ℝ) < 1 / (2304 * Real.sqrt 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hfac : 0 < ε ^ ((5 : ℝ) / 2) * (((m : ℝ) - 1) * p') :=
      mul_pos (Real.rpow_pos_of_pos hε0 _) (mul_pos hm1_pos hp'_pos)
    have hlhs : ε ^ ((5 : ℝ) / 2) / 3260 * (((m : ℝ) - 1) * p') =
        (1 / 3260 : ℝ) * (ε ^ ((5 : ℝ) / 2) * (((m : ℝ) - 1) * p')) := by ring
    have hrhs : ε ^ ((5 : ℝ) / 2) / (2304 * Real.sqrt 2) * (((m : ℝ) - 1) * p') =
        (1 / (2304 * Real.sqrt 2)) * (ε ^ ((5 : ℝ) / 2) * (((m : ℝ) - 1) * p')) := by ring
    rw [hlhs, hrhs]; exact mul_lt_mul_of_pos_right hcoeff hfac
  have h3 : Real.log (2 * (n : ℝ) + 1) ≤ ε ^ ((5 : ℝ) / 2) / 3260 * (((m : ℝ) - 1) * p') := by
    have hmul := mul_le_mul_of_nonneg_left hround (by positivity : 0 ≤ ε ^ ((5 : ℝ) / 2) / 3260)
    have hlhs : ε ^ ((5 : ℝ) / 2) / 3260 *
        (3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1)) =
        Real.log (2 * (n : ℝ) + 1) := by field_simp [(Real.rpow_pos_of_pos hε0 _).ne']
    linarith
  linarith

/-- **Exact `F3` Zero-Increment Core Extraction (via Proposition 1.2 Three-Zone Peeling).**
Given `G'` on `m ≤ n` vertices obeying the `F3` fixed-scale discrete cap at
`(γ_0 = √ε / (12√2), ε_0 = 3ε / 128)`, `m ≥ m_0^{F3}(ε)`, `Λ ≤ (1/340) ε^{3/2} ((m - 1) p')`,
and `(m - 1) p' ≥ (3260 / ε^{5/2}) ln(2n+1)`, extracts `(1 + ε)`-nearly regular `R` with
`δ(G'[R]) ≥ 1` and `|R| > (1 / 10) √ε m`. -/
theorem core_extract_f3_from_discrete_cap {m n : ℕ} (hmn : m ≤ n)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {ε Λ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hspec : CenteredSpectralCap (adjMat G') Λ)
    (hm_ge : m0_F3 ε ≤ (m : ℝ))
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hdisc : ∀ S : Finset (Fin m),
      (1 / (12 * Real.sqrt 2) * Real.sqrt ε) * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + 3 / 128 * ε) * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)))
    (hΛ : Λ ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (((m : ℝ) - 1) * combDensity G' Finset.univ))
    (hround : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      ((m : ℝ) - 1) * combDensity G' Finset.univ) :
    ∃ R : Finset (Fin m),
      IsNearlyRegular G' R (1 + ε) ∧
      HasPosMinDeg G' R ∧
      (1 / 10 : ℝ) * Real.sqrt ε * (m : ℝ) < (R.card : ℝ) := by
  have hm_gt_4462 : (4462 : ℝ) < (m : ℝ) := lt_of_lt_of_le (m0_F3_gt_4462 hε0 hε1) hm_ge
  have hm_ge2 : 2 ≤ m := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (m : ℝ))
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set p' : ℝ := combDensity G' Finset.univ
  set ρ' : ℝ := quadDensity G' Finset.univ
  have hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, adjMat G' i j) / ((m : ℝ) ^ 2) := by
    dsimp [ρ', quadDensity]; rw [Fintype.card_fin, doubleEdgeCount_cast_eq_sum_adjMat]
  have hmρ'_eq : (m : ℝ) * ρ' = ((m : ℝ) - 1) * p' := by
    dsimp [ρ', p']
    have h := quadDensity_eq_combDensity G' Finset.univ (by simpa using hm_ge2)
    rw [Finset.card_univ, Fintype.card_fin] at h; rw [h]; field_simp
  have hρ'_pos : 0 < ρ' := by
    have : 0 < (m : ℝ) * ρ' := by rw [hmρ'_eq]; exact mul_pos hm1_pos hp'_pos
    nlinarith
  set ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  have hε'_le : ε' ≤ 1 / 2 := by dsimp [ε']; linarith
  set α : ℝ := 1 / (6 * Real.sqrt 2) * Real.sqrt ε
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hsq2_lo : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hα_eq_ε' : α = (1 / 6 : ℝ) * Real.sqrt ε' := by
    dsimp [α, ε']; rw [Real.sqrt_div hε0.le]; field_simp
  have hsqε_le1 : Real.sqrt ε ≤ 1 := by
    calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
      _ = 1 := Real.sqrt_one
  have hα_lt : α < 0.11786 := by
    dsimp [α]
    have h1 : 1 / (6 * Real.sqrt 2) < 0.11786 := by rw [div_lt_iff₀ (by positivity)]; linarith
    nlinarith [Real.sqrt_pos.mpr hε0]
  have hcap_raw := lemma3_2_bernoulli_cap_general hm_ge2 G'
    (by positivity : 0 < 1 / (12 * Real.sqrt 2) * Real.sqrt ε)
    (by
      have hpos1 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
      have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
      have hlt : (1 / (12 * Real.sqrt 2) : ℝ) < 1 / (6 * Real.sqrt 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith only [hpos2]
      exact mul_lt_mul_of_pos_right hlt hpos1)
    (by positivity : 0 ≤ 3 / 128 * ε) hp'_pos hdisc (f3_bernoulli_tail hε0 hε1 hm_ge)
  have hcap : HasFractionalCap (adjMat G') α ((1 + ε' / 16) * ρ') := by
    have heq : 1 + ε' / 16 = 1 + 3 / 128 * ε + ε / 128 := by dsimp [ε']; ring
    rw [heq]; exact hcap_raw
  have hinit : ∀ w ∈ boxPolytope Finset.univ α,
      F_sh (adjMat G') Λ w ≤ (1 / 2) * α ^ 2 * (1 + ε' / 16) * ρ' := by
    intro w hw
    have hcw := hcap w hw.1 (by rw [hw.2.2])
    rw [hw.2.2] at hcw
    unfold F_sh; rw [quadForm_shiftedMat]
    have hsq_nonneg : 0 ≤ Λ * ∑ i : Fin m, (w i) ^ 2 :=
      mul_nonneg hspec.1 (Finset.sum_nonneg (fun i _ => sq_nonneg (w i)))
    have hdiv := div_le_div_of_nonneg_right
      (show quadForm (adjMat G') w - Λ * ∑ i, (w i) ^ 2 ≤
        (1 + ε' / 16) * ρ' * (α * (m : ℝ)) ^ 2 by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2)
    have hrhs : (1 + ε' / 16) * ρ' * (α * (m : ℝ)) ^ 2 / (2 * (m : ℝ) ^ 2) =
        (1 / 2) * α ^ 2 * (1 + ε' / 16) * ρ' := by field_simp
    linarith
  set κ : ℝ := Λ / ((m : ℝ) * ρ')
  have hκ0 : 0 ≤ κ := div_nonneg hspec.1 (mul_pos hm_r hρ'_pos).le
  have hε32_eq : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_one,
        Real.sqrt_eq_rpow]
  have hκ_shift : κ ≤ (1 / 10) * ε' * (1 / 2) * α := by
    dsimp [κ]; rw [hmρ'_eq, div_le_iff₀ (mul_pos hm1_pos hp'_pos)]
    have hrhs : (1 / 10 : ℝ) * ε' * (1 / 2) * α = 1 / (240 * Real.sqrt 2) * (ε * Real.sqrt ε) := by
      dsimp [ε', α]; ring
    have hcoef : (1 / 340 : ℝ) < 1 / (240 * Real.sqrt 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    rw [hε32_eq] at hΛ; rw [hrhs]
    have hpos : 0 < ε * Real.sqrt ε * (((m : ℝ) - 1) * p') := by positivity
    nlinarith
  have hκ_ε' : κ ≤ ε' / 10 := by
    have h1 : (1 / 10 : ℝ) * ε' * (1 / 2) * α ≤ ε' / 10 := by nlinarith
    linarith
  have hκ_05 : κ ≤ 0.05 := by linarith
  have hfloors := f3_floors_mid_act hm_pos G' hε'_pos hε'_le hα_lt hspec.1 hρ'_def hρ'_pos hcap hκ_05
  set c_halt : ℝ := 1 - 0.54 * ε' - 1.31 * κ
  have hfloor_halt : ∀ S : Finset (Fin m),
      α ≤ 1 - (S.card : ℝ) / (m : ℝ) →
      1 - (S.card : ℝ) / (m : ℝ) < α + α →
      c_halt * ρ' < shiftedDensity (adjMat G') Λ S := by
    intro S hD_ge hD_lt
    set D : ℝ := 1 - (S.card : ℝ) / (m : ℝ)
    have hD_pos : 0 < D := lt_of_lt_of_le hα_pos hD_ge
    have hD_lt_sq : D < (1 / 3 : ℝ) * Real.sqrt ε' := by rw [hα_eq_ε'] at hD_lt; linarith
    have hD_lt_c : D < 0.23572 := by linarith
    have hS_pos : 0 < S.card := by
      have h1 : (0.7 : ℝ) < (S.card : ℝ) / (m : ℝ) := by dsimp [D] at hD_lt_c; linarith only [hD_lt_c]
      have h2 : (0 : ℝ) < (S.card : ℝ) := lt_trans (by positivity) ((lt_div_iff₀ hm_r).mp h1)
      exact_mod_cast h2
    have hS_lt_m : S.card < m := by
      have h1 : (S.card : ℝ) / (m : ℝ) < 1 := by dsimp [D] at hD_pos; linarith
      exact_mod_cast (div_lt_one hm_r).mp h1
    have hsharp := lemma2_1_exact_sharp hm_pos (adjMat G') (adjMat_symm G') (adjMat_nonneg G')
      Λ α (ε' / 16) hspec.1 (by positivity) ρ' hρ'_def hρ'_pos hcap S hS_pos hS_lt_m hD_ge
    have hnum := f3_halt_floor_numeric hε'_pos hε'_le hκ0 hD_pos hD_lt_sq hD_lt_c
    dsimp only at hsharp hnum
    exact (lt_div_iff₀ hρ'_pos).mp (by dsimp [c_halt, D, κ] at hnum ⊢; linarith only [hsharp, hnum])
  have hcontra : (1 + ε' / 16) * Real.exp (-ε' * α / α) ≤ c_halt := by
    have hdiv : -ε' * α / α = -ε' := by field_simp [hα_pos.ne']
    rw [hdiv]
    have hexp := exp_neg_le_one_sub_three_quarters hε'_pos.le hε'_le
    have h1 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 1 + ε' / 16)
    dsimp [c_halt]; nlinarith [sq_nonneg ε']
  rcases decoupled_peeling_shift_removal_two_floor hm_ge2 (adjMat G') (adjMat_symm G')
      (adjMat_le_one G') Λ ε' α α (1 + ε' / 16) 0.66 0.85 c_halt (1 / 2) ρ'
      hspec.1 hspec.2 hε'_pos hα_pos hα_pos (by linarith) hρ'_pos (by norm_num) (by norm_num)
      (by rw [le_div_iff₀ (by linarith)]; linarith)
      hinit hfloors.1 hfloors.2 hfloor_halt hcontra hκ_shift with
    ⟨w, d_min, hw_box, hw_sum, hd_cdeg, hd_le_αm, hreg_w⟩
  have hd_pos : 0 < d_min := lt_trans (by positivity) hd_cdeg
  have hd_le_W : d_min ≤ ∑ i : Fin m, w i := by rw [hw_sum]; exact hd_le_αm
  have hreg_w' : ∀ v : Fin m, 0 < w v →
      d_min ≤ matVec (adjMat G') w v ∧ matVec (adjMat G') w v ≤ (1 + 11 / 20 * ε) * d_min := by
    intro v hv
    have h := hreg_w v hv
    have h11 : 1 + (11 / 10 : ℝ) * ε' = 1 + 11 / 20 * ε := by dsimp [ε']; ring
    rwa [h11] at h
  have hd_lb : (1 / 2) * α * (((m : ℝ) - 1) * p') < d_min := by
    have : (1 / 2) * α * ρ' * (m : ℝ) = (1 / 2) * α * (((m : ℝ) - 1) * p') := by
      rw [← hmρ'_eq]; ring
    linarith only [hd_cdeg, this]
  have hconc := f3_conc_check hε0 hm1_pos hp'_pos hd_lb hround
  rcases lemma3_3_bernoulli_rounding_general hmn G' hε0 hε1 w hw_box d_min hd_pos hd_le_W
      hreg_w' hconc with ⟨R, hR_reg, hR_pos, hR_card⟩
  refine ⟨R, hR_reg, hR_pos, ?_⟩
  rw [hw_sum] at hR_card
  have h78 : (7 / 8 : ℝ) ≤ 1 - ε / 8 := by linarith only [hε1]
  have h10 : (1 / 10 : ℝ) * Real.sqrt ε < (7 / 8) * α := by
    dsimp [α]
    have hcoef : (1 / 10 : ℝ) < (7 / 8) * (1 / (6 * Real.sqrt 2)) := by
      rw [show (7 / 8 : ℝ) * (1 / (6 * Real.sqrt 2)) = 7 / (48 * Real.sqrt 2) by ring,
          div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith only [hsq2_hi]
    have hmul := mul_lt_mul_of_pos_right hcoef (Real.sqrt_pos.mpr hε0)
    have hr : (7 / 8 : ℝ) * (1 / (6 * Real.sqrt 2)) * Real.sqrt ε =
        (7 / 8 : ℝ) * (1 / (6 * Real.sqrt 2) * Real.sqrt ε) := by ring
    linarith only [hmul, hr]
  have ha := mul_lt_mul_of_pos_right h10 hm_r
  have hb := mul_le_mul_of_nonneg_right h78 (mul_pos hα_pos hm_r).le
  have hassoc1 : (7 / 8 : ℝ) * α * (m : ℝ) = (7 / 8 : ℝ) * (α * (m : ℝ)) := by ring
  have hassoc2 : (1 - ε / 8) * α * (m : ℝ) = (1 - ε / 8) * (α * (m : ℝ)) := by ring
  linarith only [hR_card, ha, hb, hassoc1, hassoc2]

/-- Specialization of `core_extract_f3_from_discrete_cap` to any graph obeying `(AC)` at
`E ≥ C_sp(ε)`. -/
theorem core_extract_f3_from_all_scale_cap {m n : ℕ} (hmn : m ≤ n)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {ε E Λ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hE_ge : C_sp ε ≤ E)
    (hspec : CenteredSpectralCap (adjMat G') Λ)
    (hm_ge : m0_F3 ε ≤ (m : ℝ))
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ E)
    (hΛ : Λ ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (((m : ℝ) - 1) * combDensity G' Finset.univ))
    (hround : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      ((m : ℝ) - 1) * combDensity G' Finset.univ) :
    ∃ R : Finset (Fin m),
      IsNearlyRegular G' R (1 + ε) ∧
      HasPosMinDeg G' R ∧
      (1 / 10 : ℝ) * Real.sqrt ε * (m : ℝ) < (R.card : ℝ) := by
  have hC_pos : 0 < C_sp ε := lt_trans (by positivity) (C_sp_bounds hε0 hε1).1
  have hac_C : HasAllScaleCap G' Finset.univ (C_sp ε) :=
    hasAllScaleCap_mono_E G' hC_pos hE_ge hac
  set γ_0 : ℝ := 1 / (12 * Real.sqrt 2) * Real.sqrt ε
  have hγ0_pos : 0 < γ_0 := by dsimp [γ_0]; positivity
  have hm_2g : 2 / γ_0 ≤ (m : ℝ) := by
    have hsq2_hi : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2g : 2 / γ_0 = 24 * Real.sqrt 2 / Real.sqrt ε := by dsimp [γ_0]; field_simp; ring
    rw [h2g]
    have hsqε : ε ≤ Real.sqrt ε := by
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
      have hle1 : Real.sqrt ε ≤ 1 := by
        calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
          _ = 1 := Real.sqrt_one
      nlinarith [Real.sqrt_nonneg ε]
    have h1 : 24 * Real.sqrt 2 / Real.sqrt ε ≤ 34 / ε := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hε0) hε0]; nlinarith
    have h2 : 34 / ε ≤ m0_F3 ε := by
      unfold m0_F3
      have hlog : (1 : ℝ) ≤ Real.log (175 / ε) := by
        have h175 : Real.log 175 ≤ Real.log (175 / ε) :=
          Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
        linarith [log_175_gt_439_div_85]
      have : 34 / ε ≤ 864 / ε := div_le_div_of_nonneg_right (by norm_num) hε0.le
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 864) hε0]
    linarith
  have hdisc_raw := hasAllScaleCap_to_fixed_cap G' hC_pos hγ0_pos hm_2g hac_C
  have hrpow_eq : (1 / γ_0) ^ (1 / C_sp ε) = 1 + 3 / 128 * ε := by
    have h1g : 1 / γ_0 = 12 * Real.sqrt 2 / Real.sqrt ε := by dsimp [γ_0]; field_simp
    rw [h1g, Real.rpow_def_of_pos (by positivity)]
    unfold C_sp
    have hlog_pos : 0 < Real.log (12 * Real.sqrt 2 / Real.sqrt ε) := by
      have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hsqε : Real.sqrt ε ≤ 1 := by
        calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
          _ = 1 := Real.sqrt_one
      refine Real.log_pos ?_; rw [one_lt_div (Real.sqrt_pos.mpr hε0)]; linarith
    have hsimp : Real.log (12 * Real.sqrt 2 / Real.sqrt ε) *
        (1 / (Real.log (12 * Real.sqrt 2 / Real.sqrt ε) / Real.log (1 + 3 / 128 * ε))) =
        Real.log (1 + 3 / 128 * ε) := by field_simp [hlog_pos.ne']
    rw [hsimp, Real.exp_log (by linarith)]
  have hdisc : ∀ S : Finset (Fin m),
      γ_0 * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + 3 / 128 * ε) * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    intro S hS; have h := hdisc_raw S hS; rwa [hrpow_eq] at h
  exact core_extract_f3_from_discrete_cap hmn G' hε0 hε1 hspec hm_ge hp'_pos hdisc hΛ hround

end F3Core

end M1SpecAKS


