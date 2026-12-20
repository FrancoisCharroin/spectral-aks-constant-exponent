import M1SpecAKS.MasterVarianceLambda2

/-!
# Theorem 3: Bounded Positive Excess Rank `λ_{r+1}(A) ≤ Λ` (`r ≥ 1`, Gate 2 & `W_bg^*`)

Unconditional, zero-`sorry` Lean 4 formalization of Theorem 3 (`PROOFS_M1_SPEC_UNIFIED.md` §4):
1. **Section 1 (`TopRBridge`):** Exact bridge from classical `EigenvalueLe A r Λ` and centered
   `CenteredEigenvalueLe A r Λ` (keeping the **exact same `r`**) to top-`r` positive-mode
   quadratic-form bounds `BoundedPosExcessRank` and `CenteredBoundedPosExcessRank`.
2. **Section 2 (`Theorem3_1_Sparse`):** Leverage truncation, `r`-dimensional grid bucketing,
   sub-cube centered spectral annihilation, exact `θ`-cancellation, and **Theorem 3(1)**
   (`Theorem B × Gate 3`) yielding `ε`-independent `f(G, 1+ε) ≥ n^{β/(2(r+2)) - η_n/4}` (`G3-1`)
   and `f(G, 1+ε) ≥ n^{min(2β/(r+2), 1/2 - rβ/(2(r+2))) - δ'}` (`G3-2`, plus high-`β`
   `δ_0`-sharpening `min(2β/(r+2), 2/(r+4)) - δ'`) under both `EigenvalueLe` and
   `CenteredEigenvalueLe` with the same `r`.
3. **Section 3 (`Prop3_1_WbgStar`):** Exact rank-3 `(+, +, -)` polarization of `W_bg^*` and
   its zero-diagonal expected adjacency matrix `wbgStarZeroDiag`, certifying `λ_3 ≤ 0` (`r = 2`
   capture) and strict sharpness `λ_2 > 0` (`r = 1` failure) and `λ_min < 0`.
4. **Section 4 (`Gate2_Lemmas`):** All four structural lemmas of Gate 2:
   - `lemma_g2_1_spectral_radius` (`Lemma G2.1`: 5-line all-scale spectral radius `≤ 4/√(1-2/E) m p'`, `≤ 4.25 m p'` at `E = 20`),
   - `lemma_g2_2_paired_box_rebalancing` (`Lemma G2.2`: post-DI leverage truncation + dense pair + deterministic rebalancing + hereditary `H''^⊥` spectral control),
   - `lemma_g2_3_single_box_di_termination` & `lemma_g2_3_subcase1a_density` (`Lemma G2.3`),
   - `lemma_g2_4_cut_vector_cap` (`Lemma G2.4`: 6-line paired-box cut-vector `CenteredSpectralCap` bound with `Λ_box ≥ 0`).
5. **Section 5 (`Theorem3_2_Gate2`):**
   - **Theorem 3(2A) Primary Synergy (`Gate 2 × Gate 3`):** `E_syn = 500 L^{1/3}/ε`, `c_1^4` collapse, `p ≤ 1/2` absorption into `c_r^{poly}(ε) p^{4 E_syn + 1} n`, plus `r`-independent sparse bound `n^{2β/(3(E_syn+1))}` and centered corollaries.
   - **Theorem 3(2B) Standalone (`Gate 2` on `F3` + `Gate 1`):** `E_2 = max(2 C_sp, 440/ε)`, dense `f^+ > c_r(ε) p^{E_2 + 1} n`, `r`-independent sparse bound `n^{2β/(3(E_2+1))} ≥ n^{β ε / (235 ln(17/√ε))}`, and centered corollaries.
-/

open Finset BigOperators

namespace M1SpecAKS

/-! ## Section 1: Top-`r` Spectral Representation Bridges (`EigenvalueLe` & `CenteredEigenvalueLe`) -/

section TopRBridge

/-- Bounded excess positive rank (`λ_{r+1}(A) ≤ Λ` with top-`r` modes bounded by `M`):
there exist `r` vectors `u_1,…,u_r ∈ ℝⁿ` of `ℓ²`-norm at most `1` such that
`xᵀ A x ≤ Λ ‖x‖₂² + M ∑_{j=1}^r ⟨u_j, x⟩²` for all `x ∈ ℝⁿ`. -/
def BoundedPosExcessRank {n : ℕ} (A : Fin n → Fin n → ℝ) (r : ℕ) (Λ M : ℝ) : Prop :=
  ∃ u : Fin r → Fin n → ℝ,
    (∀ j : Fin r, ∑ i : Fin n, (u j i) ^ 2 ≤ 1) ∧
    (∀ x : Fin n → ℝ,
      quadForm A x ≤ Λ * (∑ i : Fin n, (x i) ^ 2) +
        M * ∑ j : Fin r, (∑ i : Fin n, u j i * x i) ^ 2)

/-- Centered bounded excess positive rank (`λ_{r+1}^⊥(A) ≤ Λ` with top-`r` modes bounded by `M`):
same bound restricted to `x ∈ 1_n^⊥` (`∑_i x_i = 0`), keeping the exact same `r`. -/
def CenteredBoundedPosExcessRank {n : ℕ} (A : Fin n → Fin n → ℝ) (r : ℕ) (Λ M : ℝ) : Prop :=
  ∃ u : Fin r → Fin n → ℝ,
    (∀ j : Fin r, ∑ i : Fin n, (u j i) ^ 2 ≤ 1) ∧
    (∀ x : Fin n → ℝ, (∑ i : Fin n, x i) = 0 →
      quadForm A x ≤ Λ * (∑ i : Fin n, (x i) ^ 2) +
        M * ∑ j : Fin r, (∑ i : Fin n, u j i * x i) ^ 2)

lemma boundedPosExcessRank_to_centered {n : ℕ} {A : Fin n → Fin n → ℝ} {r : ℕ} {Λ M : ℝ}
    (h : BoundedPosExcessRank A r Λ M) : CenteredBoundedPosExcessRank A r Λ M := by
  rcases h with ⟨u, hu, hq⟩
  exact ⟨u, hu, fun x _ => hq x⟩

/-- Trivial spectral-radius bound for any finite simple graph: `xᵀ A x ≤ n ‖x‖₂²`. -/
lemma adjMat_quadForm_le_n {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) :
    quadForm (adjMat G) x ≤ (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
  have hterm : ∀ i j : Fin n, x i * adjMat G i j * x j ≤ |x i| * |x j| := by
    intro i j
    have h0 : 0 ≤ adjMat G i j := adjMat_nonneg G i j
    have h1 : adjMat G i j ≤ 1 := adjMat_le_one G i j
    calc x i * adjMat G i j * x j
        ≤ |x i * adjMat G i j * x j| := le_abs_self _
      _ = |x i| * adjMat G i j * |x j| := by rw [abs_mul, abs_mul, abs_of_nonneg h0]
      _ ≤ |x i| * 1 * |x j| := by
          have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (x i))
          exact mul_le_mul_of_nonneg_right this (abs_nonneg (x j))
      _ = |x i| * |x j| := by ring
  have hsum : quadForm (adjMat G) x ≤ (∑ i : Fin n, |x i|) ^ 2 := by
    unfold quadForm
    calc ∑ i : Fin n, ∑ j : Fin n, x i * adjMat G i j * x j
        ≤ ∑ i : Fin n, ∑ j : Fin n, |x i| * |x j| :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = (∑ i : Fin n, |x i|) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => |x i|)
  have hlhs : (∑ i : Fin n, (1 : ℝ) * |x i|) ^ 2 = (∑ i : Fin n, |x i|) ^ 2 := by simp
  have hrhs1 : ∑ _i : Fin n, (1 : ℝ) ^ 2 = (n : ℝ) := by simp
  have hrhs2 : ∑ i : Fin n, |x i| ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => sq_abs (x i))
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact le_trans hsum hcs

/-- Bridge from classical `EigenvalueLe A r Λ` + spectral radius `A ⪯ M I` (`Λ ≥ 0`)
to `BoundedPosExcessRank A r Λ M` via `symm_spectral_decomp`. -/
theorem eigenvalueLe_to_boundedPosExcessRank {n r : ℕ} (A : Fin n → Fin n → ℝ)
    (hAsymm : IsSymmMat A) {Λ M : ℝ} (hΛ0 : 0 ≤ Λ)
    (hlam : EigenvalueLe A r Λ)
    (hM : ∀ x : Fin n → ℝ, quadForm A x ≤ M * ∑ i : Fin n, (x i) ^ 2) :
    BoundedPosExcessRank A r Λ M := by
  classical
  rcases symm_spectral_decomp A hAsymm with ⟨μ, v, horth, hparseval, _, _, hquad, _⟩
  set Sgt : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => Λ < μ j)
  have hcard_le : Sgt.card ≤ r := card_eigenvalues_gt_le A Λ hlam μ v horth hquad
  -- Every eigenvalue satisfies μ j ≤ M
  have hμ_le_M : ∀ j : Fin n, μ j ≤ M := by
    intro j
    have hq := hquad (v j)
    have hnorm : ∑ k : Fin n, (v j k) ^ 2 = 1 := by
      have := horth j j; simp only [↓reduceIte] at this
      simpa [sq] using this
    have hproj : ∀ l : Fin n, (∑ k : Fin n, v l k * v j k) ^ 2 = if l = j then 1 else 0 := by
      intro l; rw [horth l j]; split_ifs <;> norm_num
    simp_rw [hproj] at hq
    have hqj : quadForm A (v j) = μ j := by
      rw [hq]; simp
    have hMj := hM (v j)
    rw [hqj, hnorm, mul_one] at hMj
    exact hMj
  -- Pack eigenvectors of Sgt into Fin r, padding remaining slots with 0
  let emb : Fin Sgt.card ↪ Fin n := embedFin Sgt
  let u : Fin r → Fin n → ℝ := fun j i =>
    if h : j.val < Sgt.card then v (emb ⟨j.val, h⟩) i else 0
  have hu_norm : ∀ j : Fin r, ∑ i : Fin n, (u j i) ^ 2 ≤ 1 := by
    intro j
    by_cases hj : j.val < Sgt.card
    · simp only [u, hj, ↓reduceDIte]
      have := horth (emb ⟨j.val, hj⟩) (emb ⟨j.val, hj⟩)
      simp only [↓reduceIte] at this
      have hsq : ∑ i : Fin n, (v (emb ⟨j.val, hj⟩) i) ^ 2 = 1 := by simpa [sq] using this
      linarith
    · simp only [u, hj, ↓reduceDIte, sq, mul_zero, Finset.sum_const_zero]
      norm_num
  refine ⟨u, hu_norm, fun x => ?_⟩
  -- Sum over Fin r equals sum over Sgt
  have hsum_u : ∑ j : Fin r, (∑ i : Fin n, u j i * x i) ^ 2 =
      ∑ k ∈ Sgt, (∑ i : Fin n, v k i * x i) ^ 2 := by
    have hsplit : ∑ j : Fin r, (∑ i : Fin n, u j i * x i) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < Sgt.card),
          (∑ i : Fin n, u j i * x i) ^ 2 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin r => j.val < Sgt.card) Finset.univ)]
      intro j _ hj
      have hnot : ¬ j.val < Sgt.card := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      simp [u, hnot]
    rw [hsplit]
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < Sgt.card), (∑ i : Fin n, u j i * x i) ^ 2 =
        ∑ a : Fin Sgt.card, (∑ i : Fin n, v (emb a) i * x i) ^ 2 := by
      symm
      refine Finset.sum_bij (fun a _ => (⟨a.val, lt_of_lt_of_le a.isLt hcard_le⟩ : Fin r)) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩
      · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
      · intro j hj
        have hlt : j.val < Sgt.card := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro a _
        have heval : ∀ i : Fin n, u ⟨a.val, lt_of_lt_of_le a.isLt hcard_le⟩ i = v (emb a) i := fun i => by
          dsimp only [u]; rw [dif_pos a.isLt]
        simp_rw [heval]
    rw [hbij, ← Finset.sum_map Finset.univ emb (fun k => (∑ i : Fin n, v k i * x i) ^ 2)]
    exact congrArg (fun T => ∑ k ∈ T, (∑ i : Fin n, v k i * x i) ^ 2) (liftSubset_univ Sgt)
  rw [hsum_u, hquad x, ← hparseval x, Finset.mul_sum, Finset.mul_sum]
  have hsplit_all : ∑ k : Fin n, (μ k - Λ) * (∑ i : Fin n, v k i * x i) ^ 2 =
      (∑ k : Fin n, μ k * (∑ i : Fin n, v k i * x i) ^ 2) -
      ∑ k : Fin n, Λ * (∑ i : Fin n, v k i * x i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hle_gt : ∑ k : Fin n, (μ k - Λ) * (∑ i : Fin n, v k i * x i) ^ 2 ≤
      ∑ k ∈ Sgt, M * (∑ i : Fin n, v k i * x i) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun k => Λ < μ k)]
    have h1 : ∑ k ∈ Sgt, (μ k - Λ) * (∑ i : Fin n, v k i * x i) ^ 2 ≤
        ∑ k ∈ Sgt, M * (∑ i : Fin n, v k i * x i) ^ 2 := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hμM := hμ_le_M k
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ Λ < μ k),
        (μ k - Λ) * (∑ i : Fin n, v k i * x i) ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos (fun k hk => ?_)
      have hle : μ k ≤ Λ := not_lt.mp (Finset.mem_filter.mp hk).2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    change (∑ k ∈ Sgt, (μ k - Λ) * (∑ i : Fin n, v k i * x i) ^ 2) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ Λ < μ k),
        (μ k - Λ) * (∑ i : Fin n, v k i * x i) ^ 2) ≤ _
    linarith
  linarith

/-- Centered matrix `P A P` implementing `x ↦ (P x)ᵀ A (P x)` where `P x = x - (mean x) 1`. -/
noncomputable def centeredMat {n : ℕ} (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  let n_r : ℝ := (n : ℝ)
  let rowSum : Fin n → ℝ := fun i => ∑ k : Fin n, A i k
  let colSum : Fin n → ℝ := fun j => ∑ k : Fin n, A k j
  let totSum : ℝ := ∑ k : Fin n, ∑ l : Fin n, A k l
  fun i j => A i j - rowSum i / n_r - colSum j / n_r + totSum / (n_r ^ 2)

lemma centeredMat_symm {n : ℕ} (A : Fin n → Fin n → ℝ) (hAsymm : IsSymmMat A) :
    IsSymmMat (centeredMat A) := by
  intro i j
  dsimp only [centeredMat]
  have hrc : ∀ k : Fin n, (∑ l : Fin n, A k l) = ∑ l : Fin n, A l k :=
    fun k => Finset.sum_congr rfl (fun l _ => hAsymm k l)
  rw [hAsymm i j, hrc i, hrc j]; ring

lemma quadForm_centeredMat {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    quadForm (centeredMat A) x =
      quadForm A (fun i => x i - (∑ k : Fin n, x k) / (n : ℝ)) := by
  by_cases hn : n = 0
  · subst hn; simp [quadForm]
  · have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    set μ : ℝ := (∑ k : Fin n, x k) / (n : ℝ)
    have hsum_x : ∑ k : Fin n, x k = (n : ℝ) * μ := by dsimp [μ]; field_simp [hn_ne]
    unfold quadForm centeredMat
    have hlhs : ∑ i : Fin n, ∑ j : Fin n,
        x i * (A i j - (∑ k, A i k) / (n : ℝ) - (∑ k, A k j) / (n : ℝ) +
          (∑ k, ∑ l, A k l) / ((n : ℝ) ^ 2)) * x j =
        (∑ i, ∑ j, x i * A i j * x j) -
        μ * (∑ i, x i * ∑ k, A i k) -
        μ * (∑ j, (∑ k, A k j) * x j) +
        μ ^ 2 * (∑ k, ∑ l, A k l) := by
      have hterm : ∀ i j : Fin n,
          x i * (A i j - (∑ k, A i k) / (n : ℝ) - (∑ k, A k j) / (n : ℝ) +
            (∑ k, ∑ l, A k l) / ((n : ℝ) ^ 2)) * x j =
          x i * A i j * x j -
          (x i * (∑ k, A i k)) * (x j / (n : ℝ)) -
          (x i / (n : ℝ)) * ((∑ k, A k j) * x j) +
          (x i / (n : ℝ)) * (x j / (n : ℝ)) * (∑ k, ∑ l, A k l) := fun _ _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : ∑ i : Fin n, ∑ j : Fin n, (x i * ∑ k, A i k) * (x j / (n : ℝ)) =
          μ * ∑ i : Fin n, x i * ∑ k, A i k := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_div, hsum_x, mul_div_cancel_left₀ _ hn_ne,
          ← Finset.sum_mul, mul_comm]
      have hs2 : ∑ i : Fin n, ∑ j : Fin n, (x i / (n : ℝ)) * ((∑ k, A k j) * x j) =
          μ * ∑ j : Fin n, (∑ k, A k j) * x j := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, hsum_x,
          mul_div_cancel_left₀ _ hn_ne]
      have hs3 : ∑ i : Fin n, ∑ j : Fin n,
          (x i / (n : ℝ)) * (x j / (n : ℝ)) * (∑ k, ∑ l, A k l) =
          μ ^ 2 * ∑ k, ∑ l, A k l := by
        calc ∑ i : Fin n, ∑ j : Fin n, (x i / (n : ℝ)) * (x j / (n : ℝ)) * (∑ k, ∑ l, A k l)
            = (∑ i : Fin n, ∑ j : Fin n, (x i / (n : ℝ)) * (x j / (n : ℝ))) * (∑ k, ∑ l, A k l) := by
              simp_rw [← Finset.sum_mul]
          _ = ((∑ i : Fin n, x i / (n : ℝ)) * (∑ j : Fin n, x j / (n : ℝ))) * (∑ k, ∑ l, A k l) := by
              congr 1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = μ ^ 2 * ∑ k, ∑ l, A k l := by
              rw [← Finset.sum_div, hsum_x, mul_div_cancel_left₀ _ hn_ne, ← sq]
      rw [hs1, hs2, hs3]
    have hrhs : ∑ i : Fin n, ∑ j : Fin n, (x i - μ) * A i j * (x j - μ) =
        (∑ i, ∑ j, x i * A i j * x j) -
        μ * (∑ i, x i * ∑ k, A i k) -
        μ * (∑ j, (∑ k, A k j) * x j) +
        μ ^ 2 * (∑ k, ∑ l, A k l) := by
      have hterm : ∀ i j : Fin n, (x i - μ) * A i j * (x j - μ) =
          x i * A i j * x j - μ * (x i * A i j) - μ * (A i j * x j) + μ ^ 2 * A i j :=
        fun _ _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have ht1 : ∑ i : Fin n, ∑ j : Fin n, μ * (x i * A i j) = μ * ∑ i, x i * ∑ k, A i k := by
        simp_rw [← Finset.mul_sum]
      have ht2 : ∑ i : Fin n, ∑ j : Fin n, μ * (A i j * x j) = μ * ∑ j, (∑ k, A k j) * x j := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have ht3 : ∑ i : Fin n, ∑ j : Fin n, μ ^ 2 * A i j = μ ^ 2 * ∑ k, ∑ l, A k l := by
        simp_rw [← Finset.mul_sum]
      rw [ht1, ht2, ht3]
    linarith

/-- Bridge from centered `CenteredEigenvalueLe A r Λ` (`Λ ≥ 0`) + spectral radius `A ⪯ M I` (`M ≥ 0`)
to `CenteredBoundedPosExcessRank A r Λ M` with the **EXACT SAME `r`**! -/
theorem centeredEigenvalueLe_to_centeredBoundedPosExcessRank {n r : ℕ}
    (A : Fin n → Fin n → ℝ) (hAsymm : IsSymmMat A) {Λ M : ℝ}
    (hΛ0 : 0 ≤ Λ) (hM0 : 0 ≤ M)
    (hlam : CenteredEigenvalueLe A r Λ)
    (hM : ∀ x : Fin n → ℝ, quadForm A x ≤ M * ∑ i : Fin n, (x i) ^ 2) :
    CenteredBoundedPosExcessRank A r Λ M := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun _ => Fin.elim0, fun _ => by simp, fun x _ => by simp [quadForm]⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hP_norm : ∀ x : Fin n → ℝ,
        ∑ i : Fin n, (x i - (∑ k : Fin n, x k) / (n : ℝ)) ^ 2 ≤ ∑ i : Fin n, (x i) ^ 2 := by
      intro x
      set μ : ℝ := (∑ k : Fin n, x k) / (n : ℝ)
      have hsum_x : ∑ k : Fin n, x k = (n : ℝ) * μ := by dsimp [μ]; field_simp [hn_pos.ne']
      have hexp : ∑ i : Fin n, (x i - μ) ^ 2 = (∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * μ ^ 2 := by
        have ht : ∀ i : Fin n, (x i - μ) ^ 2 = (x i) ^ 2 - 2 * μ * x i + μ ^ 2 := fun _ => by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_x]
        ring
      have hnonneg : 0 ≤ (n : ℝ) * μ ^ 2 := by positivity
      linarith
    -- Lift CenteredEigenvalueLe A r Λ to EigenvalueLe (centeredMat A) r Λ with SAME r!
    have hEigP : EigenvalueLe (centeredMat A) r Λ := by
      rcases hlam with ⟨u, hu⟩
      let uP : Fin r → Fin n → ℝ := fun j i => u j i - (∑ k : Fin n, u j k) / (n : ℝ)
      refine ⟨uP, fun x hx => ?_⟩
      let y : Fin n → ℝ := fun i => x i - (∑ k : Fin n, x k) / (n : ℝ)
      have hy_sum : ∑ i : Fin n, y i = 0 := by
        dsimp [y]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne', sub_self]
      have hy_orth : ∀ j : Fin r, ∑ i : Fin n, u j i * y i = 0 := by
        intro j
        have h1 : ∑ i : Fin n, u j i * y i = ∑ i : Fin n, uP j i * x i := by
          dsimp [y, uP]
          have hsub1 : ∀ i : Fin n, u j i * (x i - (∑ k, x k) / (n : ℝ)) =
              u j i * x i - u j i * ((∑ k, x k) / (n : ℝ)) := fun _ => by ring
          have hsub2 : ∀ i : Fin n, (u j i - (∑ k, u j k) / (n : ℝ)) * x i =
              u j i * x i - ((∑ k, u j k) / (n : ℝ)) * x i := fun _ => by ring
          simp_rw [hsub1, hsub2, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [h1]; exact hx j
      rw [quadForm_centeredMat]
      exact le_trans (hu y hy_sum hy_orth) (mul_le_mul_of_nonneg_left (hP_norm x) hΛ0)
    have hMP : ∀ x : Fin n → ℝ, quadForm (centeredMat A) x ≤ M * ∑ i : Fin n, (x i) ^ 2 := by
      intro x; rw [quadForm_centeredMat]
      exact le_trans (hM _) (mul_le_mul_of_nonneg_left (hP_norm x) hM0)
    rcases eigenvalueLe_to_boundedPosExcessRank (centeredMat A) (centeredMat_symm A hAsymm)
        hΛ0 hEigP hMP with ⟨u, hu_norm, hu_quad⟩
    refine ⟨u, hu_norm, fun x hx_sum => ?_⟩
    have hq := hu_quad x
    rw [quadForm_centeredMat] at hq
    have hx_eq : (fun i : Fin n => x i - (∑ k : Fin n, x k) / (n : ℝ)) = x := by
      funext i; rw [hx_sum, zero_div, sub_zero]
    rwa [hx_eq] at hq

end TopRBridge

/-! ## Section 2: Leverage Truncation, Grid Bucketing, Box Cap & Theorem 3(1) (`Theorem B × Gate 3`) -/

section Theorem3_1_Sparse

/-- Leverage-Score Truncation: deleting `{i : ∑_j u_{j,i}² > 2r/n}` leaves `V' ⊆ Fin n` with
`|V'| ≥ n/2` and `|u_{j,i}| ≤ √(2r/n)` for all `i ∈ V'`, `j < r`. -/
theorem leverage_truncation {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (u : Fin r → Fin n → ℝ) (hu : ∀ j : Fin r, ∑ i : Fin n, (u j i) ^ 2 ≤ 1) :
    ∃ V' : Finset (Fin n),
      (n : ℝ) / 2 ≤ (V'.card : ℝ) ∧
      ∀ i ∈ V', ∀ j : Fin r, |u j i| ≤ Real.sqrt (2 * (r : ℝ) / (n : ℝ)) := by
  classical
  let lev : Fin n → ℝ := fun i => ∑ j : Fin r, (u j i) ^ 2
  let thresh : ℝ := 2 * (r : ℝ) / (n : ℝ)
  let V' : Finset (Fin n) := Finset.univ.filter (fun i => lev i ≤ thresh)
  let B : Finset (Fin n) := Finset.univ.filter (fun i => ¬ lev i ≤ thresh)
  have hsum_lev : ∑ i : Fin n, lev i ≤ (r : ℝ) := by
    calc ∑ i : Fin n, lev i
        = ∑ j : Fin r, ∑ i : Fin n, (u j i) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _j : Fin r, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hu j)
      _ = (r : ℝ) := by simp
  have hB_sum : (B.card : ℝ) * thresh ≤ ∑ i : Fin n, lev i := by
    calc (B.card : ℝ) * thresh
        = ∑ _i ∈ B, thresh := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ B, lev i := Finset.sum_le_sum (fun i hi => le_of_not_ge (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i : Fin n, lev i :=
          Finset.sum_le_univ_sum_of_nonneg (fun i => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hB_card : (B.card : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 : (B.card : ℝ) * (2 * (r : ℝ) / (n : ℝ)) ≤ (r : ℝ) := le_trans hB_sum hsum_lev
    have h2 : (B.card : ℝ) * (2 * (r : ℝ)) ≤ (r : ℝ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 hn_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hn_pos.ne'] at this
    nlinarith
  have hpart : V'.card + B.card = n := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i => lev i ≤ thresh) (fun _ => (1 : ℕ))
    simpa [V', B] using h
  refine ⟨V', ?_, ?_⟩
  · have hcast : (V'.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hpart
    linarith
  · intro i hi j
    have hlev : lev i ≤ thresh := (Finset.mem_filter.mp hi).2
    have hsq : (u j i) ^ 2 ≤ thresh := by
      have hterm : (u j i) ^ 2 ≤ ∑ j' : Fin r, (u j' i) ^ 2 :=
        Finset.single_le_sum (f := fun j' : Fin r => (u j' i) ^ 2)
          (fun j' _ => sq_nonneg (u j' i)) (Finset.mem_univ j)
      exact le_trans hterm hlev
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq

/-- 1D uniform quantization of `[-R, R]` into `L ≥ 1` intervals of half-width `R / L`. -/
noncomputable def bucket1D (R : ℝ) (L : ℕ) (t : ℝ) : ℕ :=
  min (L - 1) ⌊(t + R) / (2 * R / (L : ℝ))⌋₊

/-- Midpoint of the `k`-th interval of `[-R, R]` partitioned into `L` pieces. -/
noncomputable def midpoint1D (R : ℝ) (L : ℕ) (k : ℕ) : ℝ :=
  -R + ((k : ℝ) + 1 / 2) * (2 * R / (L : ℝ))

lemma bucket1D_lt {R : ℝ} {L : ℕ} (hL : 1 ≤ L) (t : ℝ) : bucket1D R L t < L := by
  unfold bucket1D; omega

lemma abs_sub_midpoint1D_le {R : ℝ} {L : ℕ} (hR : 0 < R) (hL : 1 ≤ L)
    {t : ℝ} (ht : |t| ≤ R) :
    |t - midpoint1D R L (bucket1D R L t)| ≤ R / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  set w : ℝ := 2 * R / (L : ℝ)
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have ht_bounds : -R ≤ t ∧ t ≤ R := abs_le.mp ht
  set z : ℝ := (t + R) / w
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hw_pos.le
  have hzL : z ≤ (L : ℝ) := by
    dsimp [z, w]
    rw [div_le_iff₀ hw_pos]
    have : (L : ℝ) * (2 * R / (L : ℝ)) = 2 * R := mul_div_cancel₀ _ hL_pos.ne'
    linarith
  set k : ℕ := bucket1D R L t
  have hk_def : k = min (L - 1) ⌊z⌋₊ := rfl
  have hk_bounds : (k : ℝ) ≤ z ∧ z ≤ (k : ℝ) + 1 := by
    by_cases hfl : ⌊z⌋₊ ≤ L - 1
    · have hk : k = ⌊z⌋₊ := by rw [hk_def]; exact Nat.min_eq_right hfl
      rw [hk]
      exact ⟨Nat.floor_le hz0, (Nat.lt_floor_add_one z).le⟩
    · have hk : k = L - 1 := by rw [hk_def]; exact Nat.min_eq_left (by omega)
      have hL_le_fl : L ≤ ⌊z⌋₊ := by omega
      have hL_le_z : (L : ℝ) ≤ z := le_trans (by exact_mod_cast hL_le_fl) (Nat.floor_le hz0)
      have hz_eq : z = (L : ℝ) := le_antisymm hzL hL_le_z
      have hk_cast : (k : ℝ) = (L : ℝ) - 1 := by
        rw [hk, Nat.cast_sub hL, Nat.cast_one]
      rw [hk_cast, hz_eq]; constructor <;> linarith
  have htw : (k : ℝ) * w ≤ t + R ∧ t + R ≤ ((k : ℝ) + 1) * w := by
    have h1 := mul_le_mul_of_nonneg_right hk_bounds.1 hw_pos.le
    have h2 := mul_le_mul_of_nonneg_right hk_bounds.2 hw_pos.le
    have hzw : z * w = t + R := div_mul_cancel₀ _ hw_pos.ne'
    exact ⟨by linarith, by linarith⟩
  rw [abs_le]
  dsimp [midpoint1D]
  have hw2 : w / 2 = R / (L : ℝ) := by dsimp [w]; ring
  constructor <;> linarith

/-- `r`-Dimensional Grid Bucketing + Pigeonhole: yields a box `B_* ⊆ V'` with
`|B_*| ≥ |V'| / L^r` and coordinate radius `≤ R / L`. -/
theorem grid_bucketing_pigeonhole {n r L : ℕ} (hL : 1 ≤ L) {R : ℝ} (hR : 0 < R)
    (V' : Finset (Fin n)) (u : Fin r → Fin n → ℝ)
    (hu : ∀ i ∈ V', ∀ j : Fin r, |u j i| ≤ R) :
    ∃ (B : Finset (Fin n)) (c : Fin r → ℝ),
      B ⊆ V' ∧
      (V'.card : ℝ) / ((L : ℝ) ^ r) ≤ (B.card : ℝ) ∧
      ∀ i ∈ B, ∀ j : Fin r, |u j i - c j| ≤ R / (L : ℝ) := by
  classical
  let boxMap : Fin n → (Fin r → Fin L) :=
    fun i j => ⟨bucket1D R L (u j i), bucket1D_lt hL (u j i)⟩
  have hsum_card : ∑ b : Fin r → Fin L, (V'.filter (fun i => boxMap i = b)).card = V'.card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := boxMap) (s := V') (t := (Finset.univ : Finset (Fin r → Fin L)))
      (fun _ _ => Finset.mem_univ _)
    exact h.symm
  have hcard_box : (Finset.univ : Finset (Fin r → Fin L)).card = L ^ r := by simp
  have huniv_ne : (Finset.univ : Finset (Fin r → Fin L)).Nonempty :=
    ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  have hex : ∃ b : Fin r → Fin L,
      (V'.card : ℝ) / ((L : ℝ) ^ r) ≤ ((V'.filter (fun i => boxMap i = b)).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt := Finset.sum_lt_sum_of_nonempty huniv_ne (fun b _ => hnone b)
    have hlhs : ∑ b : Fin r → Fin L, ((V'.filter (fun i => boxMap i = b)).card : ℝ) =
        (V'.card : ℝ) := by exact_mod_cast hsum_card
    have hLr_pos : (0 : ℝ) < (L : ℝ) ^ r := by positivity
    have hrhs : ∑ _b : Fin r → Fin L, (V'.card : ℝ) / ((L : ℝ) ^ r) = (V'.card : ℝ) := by
      rw [Finset.sum_const, hcard_box, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ hLr_pos.ne']
    linarith
  rcases hex with ⟨b, hb⟩
  refine ⟨V'.filter (fun i => boxMap i = b), fun j => midpoint1D R L (b j).val,
    Finset.filter_subset _ _, hb, ?_⟩
  intro i hi j
  rcases Finset.mem_filter.mp hi with ⟨hiV, hbox⟩
  have hval : (b j).val = bucket1D R L (u j i) := by
    have := congrFun hbox j
    exact (congrArg Fin.val this).symm
  dsimp only
  rw [hval]
  exact abs_sub_midpoint1D_le hR hL (hu i hiV j)

/-- Box Spectral Annihilation on `1_{B_*}^⊥`: works for BOTH `BoundedPosExcessRank` and
`CenteredBoundedPosExcessRank` (requiring `hquad` ONLY on `x ∈ 1_n^⊥`)! -/
theorem box_centered_spectral_cap {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Λ M δ_box : ℝ} (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (u : Fin r → Fin n → ℝ)
    (hquad : ∀ x : Fin n → ℝ, (∑ i : Fin n, x i) = 0 →
      quadForm (adjMat G) x ≤ Λ * (∑ i : Fin n, (x i) ^ 2) +
        M * ∑ j : Fin r, (∑ i : Fin n, u j i * x i) ^ 2)
    (B : Finset (Fin n)) (c : Fin r → ℝ)
    (hB : ∀ i ∈ B, ∀ j : Fin r, |u j i - c j| ≤ δ_box) :
    CenteredSpectralCap (adjMat (inducedFinGraph G B))
      (Λ + M * (r : ℝ) * (B.card : ℝ) * δ_box ^ 2) := by
  classical
  refine ⟨by positivity, ?_⟩
  intro x hx_orth
  let e := embedFin B
  let xExt : Fin n → ℝ := fun i =>
    if h : ∃ k : Fin B.card, e k = i then x (Classical.choose h) else 0
  have hxExt_eval : ∀ k : Fin B.card, xExt (e k) = x k := by
    intro k
    have hex : ∃ k' : Fin B.card, e k' = e k := ⟨k, rfl⟩
    simp only [xExt, dif_pos hex]
    exact congrArg x (e.injective (Classical.choose_spec hex))
  have hxExt_out : ∀ i : Fin n, i ∉ B → xExt i = 0 := by
    intro i hi
    have hno : ¬ ∃ k : Fin B.card, e k = i := by
      rintro ⟨k, rfl⟩; exact hi (embedFin_mem B k)
    simp [xExt, hno]
  have hsum_on_B : ∀ f : Fin n → ℝ, (∑ i : Fin n, f i * xExt i) = ∑ k : Fin B.card, f (e k) * x k := by
    intro f
    have hfilt : (∑ i : Fin n, f i * xExt i) = ∑ i ∈ B, f i * xExt i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ B)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ B), f i * xExt i = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hxExt_out i (Finset.mem_filter.mp hi).2, mul_zero])
      simp [h0]
    calc ∑ i : Fin n, f i * xExt i
        = ∑ i ∈ B, f i * xExt i := hfilt
      _ = ∑ i ∈ Finset.univ.map e, f i * xExt i :=
          congrArg (fun T => ∑ i ∈ T, f i * xExt i) (liftSubset_univ B).symm
      _ = ∑ k : Fin B.card, f (e k) * xExt (e k) := Finset.sum_map _ _ _
      _ = ∑ k : Fin B.card, f (e k) * x k := Finset.sum_congr rfl (fun k _ => by rw [hxExt_eval k])
  have hxExt_sum0 : ∑ i : Fin n, xExt i = 0 := by
    have h1 := hsum_on_B (fun _ => (1 : ℝ))
    simp only [one_mul] at h1
    rw [h1, hx_orth]
  have hnorm : ∑ i : Fin n, (xExt i) ^ 2 = ∑ k : Fin B.card, (x k) ^ 2 := by
    have h1 := hsum_on_B xExt
    have hsq1 : ∑ i : Fin n, xExt i * xExt i = ∑ i : Fin n, (xExt i) ^ 2 :=
      Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    have hsq2 : ∑ k : Fin B.card, xExt (e k) * x k = ∑ k : Fin B.card, (x k) ^ 2 :=
      Finset.sum_congr rfl (fun k _ => by rw [hxExt_eval k, sq])
    linarith
  have hq_eq : quadForm (adjMat (inducedFinGraph G B)) x = quadForm (adjMat G) xExt := by
    unfold quadForm
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, xExt i * adjMat G i j * xExt j) =
          xExt i * ∑ k : Fin B.card, adjMat G i (e k) * x k := by
      intro i
      rw [← hsum_on_B (fun j => adjMat G i j), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    simp_rw [hinner]
    have hcomm := hsum_on_B (fun i => ∑ k : Fin B.card, adjMat G i (e k) * x k)
    have hsw : ∑ i : Fin n, xExt i * (∑ k : Fin B.card, adjMat G i (e k) * x k) =
        ∑ i : Fin n, (∑ k : Fin B.card, adjMat G i (e k) * x k) * xExt i :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hsw, hcomm]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k₂ _ => ?_)
    change x k₁ * adjMat G (e k₁) (e k₂) * x k₂ = adjMat G (e k₁) (e k₂) * x k₂ * x k₁
    ring
  have hmode : ∀ j : Fin r,
      (∑ i : Fin n, u j i * xExt i) ^ 2 ≤ (B.card : ℝ) * δ_box ^ 2 * ∑ k : Fin B.card, (x k) ^ 2 := by
    intro j
    rw [hsum_on_B (u j)]
    have hshift : ∑ k : Fin B.card, u j (e k) * x k = ∑ k : Fin B.card, (u j (e k) - c j) * x k := by
      have h0 : ∑ k : Fin B.card, c j * x k = 0 := by rw [← Finset.mul_sum, hx_orth, mul_zero]
      have hsub : ∑ k : Fin B.card, (u j (e k) - c j) * x k =
          (∑ k : Fin B.card, u j (e k) * x k) - ∑ k : Fin B.card, c j * x k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    rw [hshift]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin B.card))
      (fun k => u j (e k) - c j) x
    have hrad : ∑ k : Fin B.card, (u j (e k) - c j) ^ 2 ≤ (B.card : ℝ) * δ_box ^ 2 := by
      calc ∑ k : Fin B.card, (u j (e k) - c j) ^ 2
          ≤ ∑ _k : Fin B.card, δ_box ^ 2 := Finset.sum_le_sum (fun k _ => by
              have habs := hB (e k) (embedFin_mem B k) j
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2)
        _ = (B.card : ℝ) * δ_box ^ 2 := by simp
    exact le_trans hcs (mul_le_mul_of_nonneg_right hrad
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hsum_modes : ∑ j : Fin r, (∑ i : Fin n, u j i * xExt i) ^ 2 ≤
      (r : ℝ) * (B.card : ℝ) * δ_box ^ 2 * ∑ k : Fin B.card, (x k) ^ 2 := by
    calc ∑ j : Fin r, (∑ i : Fin n, u j i * xExt i) ^ 2
        ≤ ∑ _j : Fin r, ((B.card : ℝ) * δ_box ^ 2 * ∑ k : Fin B.card, (x k) ^ 2) :=
          Finset.sum_le_sum (fun j _ => hmode j)
      _ = (r : ℝ) * (B.card : ℝ) * δ_box ^ 2 * ∑ k : Fin B.card, (x k) ^ 2 := by
          simp [mul_assoc]
  have hq := hquad xExt hxExt_sum0
  rw [← hq_eq, hnorm] at hq
  have hmul := mul_le_mul_of_nonneg_left hsum_modes hM
  linarith

/-- Shared sub-cube extraction engine for Theorem 3(1) (`G3-1` and `G3-2`):
for any grid exponent `δ_0 > 0` with `(r + 2) δ_0 ≤ β ≤ 1`, extracts a sub-cube `B` of order
`m = |B| ≥ (1 / (2 (3r)^r)) n^{1 - r δ_0}` obeying `CenteredSpectralCap (adjMat (inducedFinGraph G B)) (m^{1 - β_eff})`
with exact `θ`-cancellation identity `β_eff * log m = (2 δ_0 - η_n) * log n`. -/
lemma theorem3_1_box_extract {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {β δ_0 : ℝ} (hr : 1 ≤ r) (hβ1 : β ≤ 1) (_hδ0 : 0 < δ_0)
    (hδ_le : ((r : ℝ) + 2) * δ_0 ≤ β)
    (hspec : CenteredBoundedPosExcessRank (adjMat G) r ((n : ℝ) ^ (1 - β)) (n : ℝ))
    (hn_gt1 : (1 : ℝ) < (n : ℝ))
    (hL_dom : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ δ_0)
    (hm_gt1 : (1 : ℝ) < (1 / (2 * (3 * (r : ℝ)) ^ r)) * (n : ℝ) ^ (1 - (r : ℝ) * δ_0))
    (hβ_low_pos : 0 < 2 * δ_0 - Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ)) :
    ∃ B : Finset (Fin n),
      let c_r : ℝ := 1 / (2 * (3 * (r : ℝ)) ^ r)
      let η_n : ℝ := Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ)
      let β_low : ℝ := 2 * δ_0 - η_n
      let β_eff : ℝ := β_low * Real.log (n : ℝ) / Real.log (B.card : ℝ)
      c_r * (n : ℝ) ^ (1 - (r : ℝ) * δ_0) ≤ (B.card : ℝ) ∧
      (1 : ℝ) < (B.card : ℝ) ∧
      (B.card : ℝ) ≤ (n : ℝ) ∧
      0 < β_eff ∧ β_low ≤ β_eff ∧ β_eff ≤ 1 ∧
      CenteredSpectralCap (adjMat (inducedFinGraph G B)) ((B.card : ℝ) ^ (1 - β_eff)) := by
  set c_r : ℝ := 1 / (2 * (3 * (r : ℝ)) ^ r)
  set C_fac : ℝ := 2 * (3 * (r : ℝ)) ^ r + 1 / 2
  set η_n : ℝ := Real.log C_fac / Real.log (n : ℝ)
  set β_low : ℝ := 2 * δ_0 - η_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge1 : 1 ≤ n := by exact_mod_cast hn_gt1.le
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hcr_pos : 0 < c_r := by dsimp [c_r]; positivity
  have hinv_cr : 1 / c_r = 2 * (3 * (r : ℝ)) ^ r := by dsimp [c_r]; field_simp
  have hCfac_eq : 1 / c_r + 1 / 2 = C_fac := by rw [hinv_cr]
  have hCfac_gt : 1 / c_r < C_fac := by linarith
  rcases hspec with ⟨u, hu_norm, hquad⟩
  rcases leverage_truncation hn_ge1 hr u hu_norm with ⟨V', hV'_card, hV'_bound⟩
  let L : ℕ := ⌈2 * (r : ℝ) * (n : ℝ) ^ δ_0⌉₊
  have hL_lb : 2 * (r : ℝ) * (n : ℝ) ^ δ_0 ≤ (L : ℝ) := Nat.le_ceil _
  have hL_ge1 : 1 ≤ L := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (L : ℝ))
  have hL_ub : (L : ℝ) ≤ 3 * (r : ℝ) * (n : ℝ) ^ δ_0 := by
    have hlt : (L : ℝ) < 2 * (r : ℝ) * (n : ℝ) ^ δ_0 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  set R_rad : ℝ := Real.sqrt (2 * (r : ℝ) / (n : ℝ))
  have hR_pos : 0 < R_rad := Real.sqrt_pos.mpr (by positivity)
  rcases grid_bucketing_pigeonhole hL_ge1 hR_pos V' u hV'_bound with ⟨B, c, _, hB_card, hB_rad⟩
  set m : ℕ := B.card
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
    have h1 : B.card ≤ n := by simpa using Finset.card_le_univ B
    exact_mod_cast h1
  have hLr_ub : (L : ℝ) ^ r ≤ (3 * (r : ℝ)) ^ r * (n : ℝ) ^ ((r : ℝ) * δ_0) := by
    have h1 := pow_le_pow_left₀ (by positivity) hL_ub r
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ δ_0) r, ← Real.rpow_mul hn_pos.le,
        mul_comm δ_0 (r : ℝ)] at h1
    exact h1
  have hm_lb : c_r * (n : ℝ) ^ (1 - (r : ℝ) * δ_0) ≤ (m : ℝ) := by
    have hLr_pos : (0 : ℝ) < (L : ℝ) ^ r := by positivity
    have h1 : (n : ℝ) / (2 * (L : ℝ) ^ r) ≤ (m : ℝ) := by
      have : (n : ℝ) / (2 * (L : ℝ) ^ r) = ((n : ℝ) / 2) / ((L : ℝ) ^ r) := by ring
      rw [this]; exact le_trans (div_le_div_of_nonneg_right hV'_card hLr_pos.le) hB_card
    have h2 : c_r * (n : ℝ) ^ (1 - (r : ℝ) * δ_0) ≤ (n : ℝ) / (2 * (L : ℝ) ^ r) := by
      have hden : 2 * (L : ℝ) ^ r ≤ 2 * (3 * (r : ℝ)) ^ r * (n : ℝ) ^ ((r : ℝ) * δ_0) := by linarith
      have hlhs_eq : c_r * (n : ℝ) ^ (1 - (r : ℝ) * δ_0) =
          (n : ℝ) / (2 * (3 * (r : ℝ)) ^ r * (n : ℝ) ^ ((r : ℝ) * δ_0)) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one]; dsimp [c_r]
        have h3r_ne : (3 * (r : ℝ)) ^ r ≠ 0 := by positivity
        have hnp_ne : (n : ℝ) ^ ((r : ℝ) * δ_0) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp
      rw [hlhs_eq]; exact div_le_div_of_nonneg_left hn_pos.le (by positivity) hden
    exact le_trans h2 h1
  have hm_gt1' : (1 : ℝ) < (m : ℝ) := lt_of_lt_of_le hm_gt1 hm_lb
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1'
  have hcap_raw := box_centered_spectral_cap G (Real.rpow_nonneg hn_pos.le _) hn_pos.le
    u hquad B c hB_rad
  set β_eff : ℝ := β_low * Real.log (n : ℝ) / Real.log (m : ℝ)
  have hβeff_pos : 0 < β_eff := by dsimp [β_eff]; positivity
  have hβlow_le_eff : β_low ≤ β_eff := by
    dsimp [β_eff]; rw [le_div_iff₀ hlogm_pos]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos hm_le_n) hβ_low_pos.le
  have hβeff_le1 : β_eff ≤ 1 := by
    dsimp [β_eff]; rw [div_le_one hlogm_pos]
    have hlogm_lb : Real.log c_r + (1 - (r : ℝ) * δ_0) * Real.log (n : ℝ) ≤ Real.log (m : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hm_lb
      rwa [Real.log_mul hcr_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos] at h1
    have hβlow_logn : β_low * Real.log (n : ℝ) = 2 * δ_0 * Real.log (n : ℝ) - Real.log C_fac := by
      dsimp [β_low, η_n]; field_simp [hlogn_pos.ne']
    have hlog_cr : -Real.log c_r = Real.log (1 / c_r) := by rw [one_div, Real.log_inv]
    have hlog_cmp : Real.log (1 / c_r) < Real.log C_fac := Real.log_lt_log (by positivity) hCfac_gt
    have hdiff_ge : (1 - β) * Real.log (n : ℝ) ≤
        (1 - (r : ℝ) * δ_0) * Real.log (n : ℝ) - 2 * δ_0 * Real.log (n : ℝ) := by
      have h1 : 1 - β ≤ 1 - (r : ℝ) * δ_0 - 2 * δ_0 := by linarith
      have hmul := mul_le_mul_of_nonneg_right h1 hlogn_pos.le
      linarith
    have h1β : 0 ≤ (1 - β) * Real.log (n : ℝ) := mul_nonneg (by linarith) hlogn_pos.le
    linarith
  have hspec_m : CenteredSpectralCap (adjMat (inducedFinGraph G B)) ((m : ℝ) ^ (1 - β_eff)) := by
    refine ⟨Real.rpow_nonneg hm_pos.le _, fun x hx => ?_⟩
    have h1 := hcap_raw.2 x hx
    have hcap_le : (n : ℝ) ^ (1 - β) +
        (n : ℝ) * (r : ℝ) * (m : ℝ) * (R_rad / (L : ℝ)) ^ 2 ≤ (m : ℝ) ^ (1 - β_eff) := by
      have hterm1 : (n : ℝ) ^ (1 - β) ≤ (1 / c_r) * (n : ℝ) ^ (-(2 * δ_0)) * (m : ℝ) := by
        have hmono : (n : ℝ) ^ (1 - β) ≤ (n : ℝ) ^ (1 - ((r : ℝ) + 2) * δ_0) :=
          Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
        have hsplit : (n : ℝ) ^ (1 - ((r : ℝ) + 2) * δ_0) =
            (n : ℝ) ^ (-(2 * δ_0)) * (n : ℝ) ^ (1 - (r : ℝ) * δ_0) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_left hm_lb (by positivity : 0 ≤ (1 / c_r) * (n : ℝ) ^ (-(2 * δ_0)))
        have hsimp : (1 / c_r) * (n : ℝ) ^ (-(2 * δ_0)) * (c_r * (n : ℝ) ^ (1 - (r : ℝ) * δ_0)) =
            (n : ℝ) ^ (-(2 * δ_0)) * (n : ℝ) ^ (1 - (r : ℝ) * δ_0) := by
          field_simp [hcr_pos.ne']
        linarith
      have hterm2 : (n : ℝ) * (r : ℝ) * (m : ℝ) * (R_rad / (L : ℝ)) ^ 2 ≤
          (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 * δ_0)) * (m : ℝ) := by
        have hRsq : R_rad ^ 2 = 2 * (r : ℝ) / (n : ℝ) := Real.sq_sqrt (by positivity)
        have hLsq : 4 * (r : ℝ) ^ 2 * ((n : ℝ) ^ δ_0) ^ 2 ≤ (L : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hL_lb 2
          linarith [show (2 * (r : ℝ) * (n : ℝ) ^ δ_0) ^ 2 = 4 * (r : ℝ) ^ 2 * ((n : ℝ) ^ δ_0) ^ 2 by ring]
        have hnp2 : ((n : ℝ) ^ δ_0) ^ 2 = (n : ℝ) ^ (2 * δ_0) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ δ_0) 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
        have hLsq' : 4 * (r : ℝ) ^ 2 * (n : ℝ) ^ (2 * δ_0) ≤ (L : ℝ) ^ 2 := by rwa [hnp2] at hLsq
        have hLHS_simp : (n : ℝ) * (r : ℝ) * (m : ℝ) * (R_rad / (L : ℝ)) ^ 2 =
            (2 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) * (m : ℝ) := by
          rw [div_pow, hRsq]; field_simp [hn_pos.ne']
        rw [hLHS_simp]
        have hdiv : 2 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 * δ_0)) := by
          rw [Real.rpow_neg hn_pos.le, one_div, ← div_eq_mul_inv,
              div_le_div_iff₀ (by positivity) (by positivity)]
          have : 2 * (r : ℝ) ^ 2 * (2 * (n : ℝ) ^ (2 * δ_0)) = 4 * (r : ℝ) ^ 2 * (n : ℝ) ^ (2 * δ_0) := by ring
          linarith
        exact mul_le_mul_of_nonneg_right hdiv hm_pos.le
      have hrhs_eq : (m : ℝ) ^ (1 - β_eff) = C_fac * (n : ℝ) ^ (-(2 * δ_0)) * (m : ℝ) := by
        rw [Real.rpow_sub hm_pos, Real.rpow_one, Real.rpow_def_of_pos hm_pos]
        have hexp : Real.log (m : ℝ) * β_eff = 2 * δ_0 * Real.log (n : ℝ) - Real.log C_fac := by
          dsimp [β_eff, β_low, η_n]; field_simp [hlogm_pos.ne', hlogn_pos.ne']
        rw [hexp, Real.exp_sub, Real.exp_log (by positivity : 0 < C_fac)]
        have hnp : Real.exp (2 * δ_0 * Real.log (n : ℝ)) = (n : ℝ) ^ (2 * δ_0) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
        rw [hnp, Real.rpow_neg hn_pos.le]
        have hne : (n : ℝ) ^ (2 * δ_0) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp
      have hsum_fac : (1 / c_r) * (n : ℝ) ^ (-(2 * δ_0)) * (m : ℝ) +
          (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 * δ_0)) * (m : ℝ) = C_fac * (n : ℝ) ^ (-(2 * δ_0)) * (m : ℝ) := by
        rw [← hCfac_eq]; ring
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcap_le
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  exact ⟨B, hm_lb, hm_gt1', hm_le_n, hβeff_pos, hβlow_le_eff, hβeff_le1, hspec_m⟩

/-- Monotonicity of `n1_g3_1 ε β` in `β`: larger `β` requires a smaller threshold. -/
lemma n1_g3_1_anti_beta {ε β₁ β₂ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hβ1 : 0 < β₁) (hβ12 : β₁ ≤ β₂) (hβ2 : β₂ ≤ 1) :
    n1_g3_1 ε β₂ ≤ n1_g3_1 ε β₁ := by
  unfold n1_g3_1 M2_g3_1
  have hβ2_pos : 0 < β₂ := lt_of_lt_of_le hβ1 hβ12
  have hlog40 : (3 : ℝ) < Real.log (40 / ε) := by
    have h1 := log_40_bounds.1
    have h2 := Real.log_le_log (by norm_num) (show (40 : ℝ) ≤ 40 / ε by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have hε3_pos : 0 < ε ^ 3 := pow_pos hε0 3
  have hε3_le1 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
  set M₁ : ℝ := 925000 * Real.log (40 / ε) / (β₁ * ε ^ 3)
  set M₂ : ℝ := 925000 * Real.log (40 / ε) / (β₂ * ε ^ 3)
  have hM2_le_M1 : M₂ ≤ M₁ :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hβ1 hε3_pos)
      (mul_le_mul_of_nonneg_right hβ12 hε3_pos.le)
  have hM2_ge : (925000 : ℝ) ≤ M₂ := by
    dsimp [M₂]; rw [le_div_iff₀ (mul_pos hβ2_pos hε3_pos)]
    have h1 : β₂ * ε ^ 3 ≤ 1 := mul_le_one₀ hβ2 hε3_pos.le hε3_le1
    nlinarith
  have hlog_ge1 : (1 : ℝ) < Real.log (6 * M₂) := by
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hbase_le : 2 * M₂ * Real.log (6 * M₂) ≤ 2 * M₁ * Real.log (6 * M₁) :=
    mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith)) (by linarith) (by linarith)
  have hbase_ge1 : (1 : ℝ) ≤ 2 * M₂ * Real.log (6 * M₂) := by nlinarith
  have hexp_le : 5 / (2 * β₂) ≤ 5 / (2 * β₁) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc (2 * M₂ * Real.log (6 * M₂)) ^ (5 / (2 * β₂))
      ≤ (2 * M₂ * Real.log (6 * M₂)) ^ (5 / (2 * β₁)) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
    _ ≤ (2 * M₁ * Real.log (6 * M₁)) ^ (5 / (2 * β₁)) :=
        Real.rpow_le_rpow (by linarith) hbase_le (by positivity)

/-- **Theorem 3(1a) Core (`G3-1` Black-Box, `E_0 = 2`):**
Under `CenteredBoundedPosExcessRank (adjMat G) r (n^{1-β}) n`, yields `ε`-independent
`f(G, 1+ε) ≥ n^{β/(2(r+2)) - η_n/4}` where `η_n = ln(2(3r)^r + 1/2) / ln n`. -/
theorem theorem3_1_g3_1_core {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hspec : CenteredBoundedPosExcessRank (adjMat G) r ((n : ℝ) ^ (1 - β)) (n : ℝ))
    (hn_gt1 : (1 : ℝ) < (n : ℝ))
    (hL_dom : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (β / ((r : ℝ) + 2)))
    (hβ_low_pos : 0 < 2 * (β / ((r : ℝ) + 2)) -
      Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ))
    (hn1_box : n1_g3_1 ε (2 * (β / ((r : ℝ) + 2)) -
        Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ)) ≤
      (1 / (2 * (3 * (r : ℝ)) ^ r)) * (n : ℝ) ^ (1 - (r : ℝ) * (β / ((r : ℝ) + 2)))) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (β / (2 * ((r : ℝ) + 2)) -
        Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / (4 * Real.log (n : ℝ))) ≤ (R.card : ℝ) := by
  set δ_0 : ℝ := β / ((r : ℝ) + 2)
  set η_n : ℝ := Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ)
  set β_low : ℝ := 2 * δ_0 - η_n
  have hδ0_pos : 0 < δ_0 := by dsimp [δ_0]; positivity
  have hδ_le : ((r : ℝ) + 2) * δ_0 ≤ β := by
    dsimp [δ_0]; rw [mul_div_cancel₀ _ (by positivity)]
  have hβ_low_le1 : β_low ≤ 1 := by
    have h2δ : 2 * δ_0 ≤ 1 := by dsimp [δ_0]; rw [mul_div_assoc', div_le_one (by positivity)]; linarith
    have hC1 : (1 : ℝ) < 2 * (3 * (r : ℝ)) ^ r + 1 / 2 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hpow : (1 : ℝ) ≤ (3 * (r : ℝ)) ^ r := one_le_pow₀ (by linarith)
      linarith
    have hη0 : 0 < η_n := div_pos (Real.log_pos hC1) (Real.log_pos hn_gt1)
    linarith
  have hm_gt1 : (1 : ℝ) < (1 / (2 * (3 * (r : ℝ)) ^ r)) * (n : ℝ) ^ (1 - (r : ℝ) * δ_0) := by
    have hn1_gt1 : (1 : ℝ) < n1_g3_1 ε β_low := by
      unfold n1_g3_1 M2_g3_1
      have hlog40 : (3 : ℝ) < Real.log (40 / ε) := by
        have h2 := Real.log_le_log (by norm_num) (show (40 : ℝ) ≤ 40 / ε by rw [le_div_iff₀ hε0]; linarith)
        linarith [log_40_bounds.1]
      have hM : (925000 : ℝ) ≤ 925000 * Real.log (40 / ε) / (β_low * ε ^ 3) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : β_low * ε ^ 3 ≤ 1 := mul_le_one₀ hβ_low_le1 (pow_nonneg hε0.le 3) (pow_le_one₀ hε0.le hε1)
        nlinarith
      have hlogM : (1 : ℝ) < Real.log (6 * (925000 * Real.log (40 / ε) / (β_low * ε ^ 3))) :=
        (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
      have hbase : (1 : ℝ) < 2 * (925000 * Real.log (40 / ε) / (β_low * ε ^ 3)) *
          Real.log (6 * (925000 * Real.log (40 / ε) / (β_low * ε ^ 3))) := by nlinarith
      exact Real.one_lt_rpow hbase (by positivity)
    exact lt_of_lt_of_le hn1_gt1 hn1_box
  rcases theorem3_1_box_extract G hr hβ1 hδ0_pos hδ_le hspec hn_gt1 hL_dom hm_gt1 hβ_low_pos with
    ⟨B, hm_lb, hm_gt1', _, hβeff_pos, hβlow_le_eff, hβeff_le1, hspec_m⟩
  set β_eff : ℝ := β_low * Real.log (n : ℝ) / Real.log (B.card : ℝ)
  have hm_n1 : n1_g3_1 ε β_eff ≤ (B.card : ℝ) :=
    le_trans (n1_g3_1_anti_beta hε0 hε1 hβ_low_pos hβlow_le_eff hβeff_le1) (le_trans hn1_box hm_lb)
  rcases theorem_g3_1_sparse_unconditional (inducedFinGraph G B) hε0 hε1 hβeff_pos hβeff_le1
      hspec_m hm_n1 with ⟨R', hR'_reg, hR'_card⟩
  refine ⟨liftSubset B R', isNearlyRegular_liftSubset G B R' (1 + ε) hR'_reg, ?_⟩
  rw [liftSubset_card]
  have hcancel : (n : ℝ) ^ (β / (2 * ((r : ℝ) + 2)) -
      Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / (4 * Real.log (n : ℝ))) =
      (B.card : ℝ) ^ ((1 / 4 : ℝ) * β_eff) := by
    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
    congr 1
    dsimp [β_eff, β_low, δ_0, η_n]
    have hlogm_ne : Real.log (B.card : ℝ) ≠ 0 := (Real.log_pos hm_gt1').ne'
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn_gt1).ne'
    field_simp [hlogm_ne, hlogn_ne, (show (r : ℝ) + 2 ≠ 0 by positivity)]; ring
  rw [hcancel]; exact hR'_card

/-- **Theorem 3(1a) under Classical `EigenvalueLe (adjMat G) r (n^{1-β})`** (`E_0 = 2`). -/
theorem theorem3_1_g3_1_eigenvalueLe {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlam : EigenvalueLe (adjMat G) r ((n : ℝ) ^ (1 - β)))
    (hn_gt1 : (1 : ℝ) < (n : ℝ))
    (hL_dom : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (β / ((r : ℝ) + 2)))
    (hβ_low_pos : 0 < 2 * (β / ((r : ℝ) + 2)) -
      Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ))
    (hn1_box : n1_g3_1 ε (2 * (β / ((r : ℝ) + 2)) -
        Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ)) ≤
      (1 / (2 * (3 * (r : ℝ)) ^ r)) * (n : ℝ) ^ (1 - (r : ℝ) * (β / ((r : ℝ) + 2)))) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (β / (2 * ((r : ℝ) + 2)) -
        Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / (4 * Real.log (n : ℝ))) ≤ (R.card : ℝ) := by
  have hspec := boundedPosExcessRank_to_centered
    (eigenvalueLe_to_boundedPosExcessRank (adjMat G) (adjMat_symm G)
      (Real.rpow_nonneg (by linarith) _) hlam (adjMat_quadForm_le_n G))
  exact theorem3_1_g3_1_core G hr hε0 hε1 hβ0 hβ1 hspec hn_gt1 hL_dom hβ_low_pos hn1_box

/-- **Theorem 3(1a) under Centered `CenteredEigenvalueLe (adjMat G) r (n^{1-β})`** (exact same `r`!). -/
theorem theorem3_1_g3_1_centeredEigenvalueLe {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlam : CenteredEigenvalueLe (adjMat G) r ((n : ℝ) ^ (1 - β)))
    (hn_gt1 : (1 : ℝ) < (n : ℝ))
    (hL_dom : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (β / ((r : ℝ) + 2)))
    (hβ_low_pos : 0 < 2 * (β / ((r : ℝ) + 2)) -
      Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ))
    (hn1_box : n1_g3_1 ε (2 * (β / ((r : ℝ) + 2)) -
        Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ)) ≤
      (1 / (2 * (3 * (r : ℝ)) ^ r)) * (n : ℝ) ^ (1 - (r : ℝ) * (β / ((r : ℝ) + 2)))) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (β / (2 * ((r : ℝ) + 2)) -
        Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / (4 * Real.log (n : ℝ))) ≤ (R.card : ℝ) := by
  have hspec := centeredEigenvalueLe_to_centeredBoundedPosExcessRank (adjMat G) (adjMat_symm G)
    (Real.rpow_nonneg (by linarith) _) (by linarith) hlam (adjMat_quadForm_le_n G)
  exact theorem3_1_g3_1_core G hr hε0 hε1 hβ0 hβ1 hspec hn_gt1 hL_dom hβ_low_pos hn1_box

/-- **Theorem 3(1b) General `δ_0` Core (`G3-2` Black-Box, `E_0 = 1 + δ`):**
For ANY `δ_0 ∈ (0, β / (r+2)]` and ANY slack `δ' > 0`, yields
`f(G, 1+ε) ≥ n^{min(2 δ_0, 1/2 - r δ_0 / 2) - δ'}`! -/
theorem theorem3_1_g3_2_general_delta0 {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β δ_0 δ' : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ1 : β ≤ 1)
    (hδ0 : 0 < δ_0) (hδ_le : ((r : ℝ) + 2) * δ_0 ≤ β) (hδ'0 : 0 < δ')
    (hspec : CenteredBoundedPosExcessRank (adjMat G) r ((n : ℝ) ^ (1 - β)) (n : ℝ))
    (hn_gt1 : (1 : ℝ) < (n : ℝ))
    (hL_dom : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ δ_0)
    (hη_le : Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ) ≤ δ' / 2)
    (hβ_low_pos : 0 < 2 * δ_0 - Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ))
    (hn1_box : n1_g3_2 ε (δ' / 2) ≤
      (1 / (2 * (3 * (r : ℝ)) ^ r)) * (n : ℝ) ^ (1 - (r : ℝ) * δ_0)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (min (2 * δ_0) (1 / 2 - (r : ℝ) * δ_0 / 2) - δ') ≤ (R.card : ℝ) := by
  by_cases hδ'_ge1 : (1 : ℝ) ≤ δ'
  · have hn_pos : 0 < n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
    let R : Finset (Fin n) := {⟨0, hn_pos⟩}
    have hR_ind : IsIndepSet G R := by
      intro u hu v hv hadj
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj
      exact G.loopless.irrefl _ hadj
    refine ⟨R, isNearlyRegular_of_isIndepSet G R (1 + ε) hR_ind, ?_⟩
    rw [Finset.card_singleton, Nat.cast_one]
    have hexp_le0 : min (2 * δ_0) (1 / 2 - (r : ℝ) * δ_0 / 2) - δ' ≤ 0 := by
      have : min (2 * δ_0) (1 / 2 - (r : ℝ) * δ_0 / 2) ≤ 1 / 2 - (r : ℝ) * δ_0 / 2 := min_le_right _ _
      have hrδ : 0 ≤ (r : ℝ) * δ_0 / 2 := by positivity
      linarith
    calc (n : ℝ) ^ (min (2 * δ_0) (1 / 2 - (r : ℝ) * δ_0 / 2) - δ')
        ≤ (n : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_gt1.le hexp_le0
      _ = 1 := Real.rpow_zero _
  · push Not at hδ'_ge1
    set c_r : ℝ := 1 / (2 * (3 * (r : ℝ)) ^ r)
    set C_fac : ℝ := 2 * (3 * (r : ℝ)) ^ r + 1 / 2
    set η_n : ℝ := Real.log C_fac / Real.log (n : ℝ)
    set β_low : ℝ := 2 * δ_0 - η_n
    have hn1_gt2 : (2 : ℝ) < n1_g3_2 ε (δ' / 2) := two_lt_n1_g3_2 hε0 hε1 (by positivity)
    have hm_gt1 : (1 : ℝ) < c_r * (n : ℝ) ^ (1 - (r : ℝ) * δ_0) := by linarith
    rcases theorem3_1_box_extract G hr hβ1 hδ0 hδ_le hspec hn_gt1 hL_dom hm_gt1 hβ_low_pos with
      ⟨B, hm_lb, hm_gt1', hm_le_n, hβeff_pos, _, hβeff_le1, hspec_m⟩
    set β_eff : ℝ := β_low * Real.log (n : ℝ) / Real.log (B.card : ℝ)
    have hm_n1 : n1_g3_2 ε (δ' / 2) ≤ (B.card : ℝ) := le_trans hn1_box hm_lb
    rcases theorem_g3_2_sparse_unconditional (inducedFinGraph G B) hε0 hε1 hβeff_pos hβeff_le1
        (by positivity) hspec_m hm_n1 with ⟨R', hR'_reg, hR'_card⟩
    refine ⟨liftSubset B R', isNearlyRegular_liftSubset G B R' (1 + ε) hR'_reg, ?_⟩
    rw [liftSubset_card]
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hlogm_pos : 0 < Real.log (B.card : ℝ) := Real.log_pos hm_gt1'
    have hlogm_le : Real.log (B.card : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) hm_le_n
    -- Compare logs: (min (2 δ_0) (1/2 - r δ_0/2) - δ') * log n ≤ (min β_eff (1/2) - δ'/2) * log m
    have hpow_le : (n : ℝ) ^ (min (2 * δ_0) (1 / 2 - (r : ℝ) * δ_0 / 2) - δ') ≤
        (B.card : ℝ) ^ (min β_eff (1 / 2) - δ' / 2) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
      refine Real.exp_le_exp.mpr ?_
      have hlogm_lb : (1 - (r : ℝ) * δ_0 - η_n) * Real.log (n : ℝ) ≤ Real.log (B.card : ℝ) := by
        have hcr_pos : 0 < c_r := by dsimp [c_r]; positivity
        have hinv_lt : 1 / c_r < C_fac := by
          dsimp [c_r, C_fac]; rw [one_div_one_div]; linarith
        have hlog_cr : Real.log (1 / c_r) < Real.log C_fac := Real.log_lt_log (by positivity) hinv_lt
        have h1 := Real.log_le_log (by positivity) hm_lb
        rw [Real.log_mul hcr_pos.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
            Real.log_rpow (by linarith)] at h1
        have hneg : -Real.log c_r = Real.log (1 / c_r) := by rw [one_div, Real.log_inv]
        have hη_mul : η_n * Real.log (n : ℝ) = Real.log C_fac := by
          dsimp [η_n]; field_simp [hlogn_pos.ne']
        linarith
      by_cases hcase : β_eff ≤ 1 / 2
      · rw [min_eq_left hcase]
        have hβeff_mul : Real.log (B.card : ℝ) * β_eff = (2 * δ_0 - η_n) * Real.log (n : ℝ) := by
          dsimp [β_eff, β_low]; field_simp [hlogm_pos.ne']
        have hδ_le' : Real.log (B.card : ℝ) * (δ' / 2) ≤ Real.log (n : ℝ) * (δ' / 2) :=
          mul_le_mul_of_nonneg_right hlogm_le (by positivity)
        have hmin_le : min (2 * δ_0) (1 / 2 - (r : ℝ) * δ_0 / 2) ≤ 2 * δ_0 := min_le_left _ _
        have h1 : Real.log (n : ℝ) * (min (2 * δ_0) (1 / 2 - (r : ℝ) * δ_0 / 2) - δ') ≤
            Real.log (n : ℝ) * (2 * δ_0 - δ') :=
          mul_le_mul_of_nonneg_left (by linarith) hlogn_pos.le
        have h2 : Real.log (n : ℝ) * (2 * δ_0 - δ') ≤
            Real.log (n : ℝ) * (2 * δ_0 - η_n - δ' / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hlogn_pos.le
        linarith
      · rw [min_eq_right (le_of_not_ge hcase)]
        have hhalf_pos : 0 < 1 / 2 - δ' / 2 := by linarith
        have hmin_le : min (2 * δ_0) (1 / 2 - (r : ℝ) * δ_0 / 2) ≤ 1 / 2 - (r : ℝ) * δ_0 / 2 :=
          min_le_right _ _
        have h1 : Real.log (n : ℝ) * (min (2 * δ_0) (1 / 2 - (r : ℝ) * δ_0 / 2) - δ') ≤
            Real.log (n : ℝ) * (1 / 2 - (r : ℝ) * δ_0 / 2 - δ') :=
          mul_le_mul_of_nonneg_left (by linarith) hlogn_pos.le
        have hη0 : 0 ≤ η_n := by
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hpow : (1 : ℝ) ≤ (3 * (r : ℝ)) ^ r := one_le_pow₀ (by linarith)
          exact div_nonneg (Real.log_nonneg (by dsimp [C_fac]; linarith)) hlogn_pos.le
        have halg : 1 / 2 - (r : ℝ) * δ_0 / 2 - δ' ≤
            (1 - (r : ℝ) * δ_0 - η_n) * (1 / 2 - δ' / 2) := by
          have hdiff : (1 - (r : ℝ) * δ_0 - η_n) * (1 / 2 - δ' / 2) -
              (1 / 2 - (r : ℝ) * δ_0 / 2 - δ') =
              (δ' - η_n) / 2 + (δ' / 2) * ((r : ℝ) * δ_0 + η_n) := by ring
          have hnonneg : 0 ≤ (δ' - η_n) / 2 + (δ' / 2) * ((r : ℝ) * δ_0 + η_n) := by
            have : 0 ≤ (δ' / 2) * ((r : ℝ) * δ_0 + η_n) := by positivity
            linarith
          linarith
        have h2 : Real.log (n : ℝ) * (1 / 2 - (r : ℝ) * δ_0 / 2 - δ') ≤
            (1 - (r : ℝ) * δ_0 - η_n) * Real.log (n : ℝ) * (1 / 2 - δ' / 2) := by
          have := mul_le_mul_of_nonneg_left halg hlogn_pos.le; linarith
        have h3 := mul_le_mul_of_nonneg_right hlogm_lb hhalf_pos.le
        linarith
    exact le_trans hpow_le hR'_card

/-- **Theorem 3(1b) under Classical `EigenvalueLe (adjMat G) r (n^{1-β})`** (`E_0 = 1 + δ`):
`f(G, 1+ε) ≥ n^{min(2β/(r+2), 1/2 - rβ/(2(r+2))) - δ'}`. -/
theorem theorem3_1_g3_2_eigenvalueLe {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β δ' : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ'0 : 0 < δ')
    (hlam : EigenvalueLe (adjMat G) r ((n : ℝ) ^ (1 - β)))
    (hn_gt1 : (1 : ℝ) < (n : ℝ))
    (hL_dom : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (β / ((r : ℝ) + 2)))
    (hη_le : Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ) ≤ δ' / 2)
    (hβ_low_pos : 0 < 2 * (β / ((r : ℝ) + 2)) -
      Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ))
    (hn1_box : n1_g3_2 ε (δ' / 2) ≤
      (1 / (2 * (3 * (r : ℝ)) ^ r)) * (n : ℝ) ^ (1 - (r : ℝ) * (β / ((r : ℝ) + 2)))) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (min (2 * β / ((r : ℝ) + 2)) (1 / 2 - (r : ℝ) * β / (2 * ((r : ℝ) + 2))) - δ') ≤
        (R.card : ℝ) := by
  have hspec := boundedPosExcessRank_to_centered
    (eigenvalueLe_to_boundedPosExcessRank (adjMat G) (adjMat_symm G)
      (Real.rpow_nonneg (by linarith) _) hlam (adjMat_quadForm_le_n G))
  have hδ0 : 0 < β / ((r : ℝ) + 2) := by positivity
  have hδ_le : ((r : ℝ) + 2) * (β / ((r : ℝ) + 2)) ≤ β := by
    rw [mul_div_cancel₀ _ (by positivity)]
  rcases theorem3_1_g3_2_general_delta0 G hr hε0 hε1 hβ1 hδ0 hδ_le hδ'0 hspec hn_gt1
      hL_dom hη_le hβ_low_pos hn1_box with ⟨R, hR_reg, hR_card⟩
  refine ⟨R, hR_reg, ?_⟩
  have h1 : 2 * (β / ((r : ℝ) + 2)) = 2 * β / ((r : ℝ) + 2) := by ring
  have h2 : 1 / 2 - (r : ℝ) * (β / ((r : ℝ) + 2)) / 2 =
      1 / 2 - (r : ℝ) * β / (2 * ((r : ℝ) + 2)) := by
    field_simp [show (r : ℝ) + 2 ≠ 0 by positivity]
  rwa [h1, h2] at hR_card

/-- **Theorem 3(1b) under Centered `CenteredEigenvalueLe (adjMat G) r (n^{1-β})`** (exact same `r`!). -/
theorem theorem3_1_g3_2_centeredEigenvalueLe {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β δ' : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ'0 : 0 < δ')
    (hlam : CenteredEigenvalueLe (adjMat G) r ((n : ℝ) ^ (1 - β)))
    (hn_gt1 : (1 : ℝ) < (n : ℝ))
    (hL_dom : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (β / ((r : ℝ) + 2)))
    (hη_le : Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ) ≤ δ' / 2)
    (hβ_low_pos : 0 < 2 * (β / ((r : ℝ) + 2)) -
      Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ))
    (hn1_box : n1_g3_2 ε (δ' / 2) ≤
      (1 / (2 * (3 * (r : ℝ)) ^ r)) * (n : ℝ) ^ (1 - (r : ℝ) * (β / ((r : ℝ) + 2)))) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (min (2 * β / ((r : ℝ) + 2)) (1 / 2 - (r : ℝ) * β / (2 * ((r : ℝ) + 2))) - δ') ≤
        (R.card : ℝ) := by
  have hspec := centeredEigenvalueLe_to_centeredBoundedPosExcessRank (adjMat G) (adjMat_symm G)
    (Real.rpow_nonneg (by linarith) _) (by linarith) hlam (adjMat_quadForm_le_n G)
  have hδ0 : 0 < β / ((r : ℝ) + 2) := by positivity
  have hδ_le : ((r : ℝ) + 2) * (β / ((r : ℝ) + 2)) ≤ β := by
    rw [mul_div_cancel₀ _ (by positivity)]
  rcases theorem3_1_g3_2_general_delta0 G hr hε0 hε1 hβ1 hδ0 hδ_le hδ'0 hspec hn_gt1
      hL_dom hη_le hβ_low_pos hn1_box with ⟨R, hR_reg, hR_card⟩
  refine ⟨R, hR_reg, ?_⟩
  have h1 : 2 * (β / ((r : ℝ) + 2)) = 2 * β / ((r : ℝ) + 2) := by ring
  have h2 : 1 / 2 - (r : ℝ) * (β / ((r : ℝ) + 2)) / 2 =
      1 / 2 - (r : ℝ) * β / (2 * ((r : ℝ) + 2)) := by
    field_simp [show (r : ℝ) + 2 ≠ 0 by positivity]
  rwa [h1, h2] at hR_card

/-- **Theorem 3(1b) High-`β` `δ_0`-Sharpening Remark:**
Dialing `δ_0 = min(β/(r+2), 1/(r+4))` yields `f(G, 1+ε) ≥ n^{min(2β/(r+2), 2/(r+4)) - δ'}`! -/
theorem theorem3_1_g3_2_high_beta_sharpening {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β δ' : ℝ} (hr : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ'0 : 0 < δ')
    (hspec : CenteredBoundedPosExcessRank (adjMat G) r ((n : ℝ) ^ (1 - β)) (n : ℝ))
    (hn_gt1 : (1 : ℝ) < (n : ℝ))
    (hL_dom : (1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (min (β / ((r : ℝ) + 2)) (1 / ((r : ℝ) + 4))))
    (hη_le : Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ) ≤ δ' / 2)
    (hβ_low_pos : 0 < 2 * min (β / ((r : ℝ) + 2)) (1 / ((r : ℝ) + 4)) -
      Real.log (2 * (3 * (r : ℝ)) ^ r + 1 / 2) / Real.log (n : ℝ))
    (hn1_box : n1_g3_2 ε (δ' / 2) ≤
      (1 / (2 * (3 * (r : ℝ)) ^ r)) *
        (n : ℝ) ^ (1 - (r : ℝ) * min (β / ((r : ℝ) + 2)) (1 / ((r : ℝ) + 4)))) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (min (2 * β / ((r : ℝ) + 2)) (2 / ((r : ℝ) + 4)) - δ') ≤ (R.card : ℝ) := by
  set δ_0 : ℝ := min (β / ((r : ℝ) + 2)) (1 / ((r : ℝ) + 4))
  have hδ0 : 0 < δ_0 := lt_min (by positivity) (by positivity)
  have hδ_le : ((r : ℝ) + 2) * δ_0 ≤ β := by
    calc ((r : ℝ) + 2) * δ_0 ≤ ((r : ℝ) + 2) * (β / ((r : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = β := mul_div_cancel₀ _ (by positivity)
  rcases theorem3_1_g3_2_general_delta0 G hr hε0 hε1 hβ1 hδ0 hδ_le hδ'0 hspec hn_gt1
      hL_dom hη_le hβ_low_pos hn1_box with ⟨R, hR_reg, hR_card⟩
  refine ⟨R, hR_reg, ?_⟩
  have h2δ_le : 2 * δ_0 ≤ 1 / 2 - (r : ℝ) * δ_0 / 2 := by
    have hle : δ_0 ≤ 1 / ((r : ℝ) + 4) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ (r : ℝ) + 4 by positivity)
    rw [mul_one_div_cancel (by positivity)] at hmul
    linarith
  rw [min_eq_left h2δ_le] at hR_card
  have heq : 2 * δ_0 = min (2 * β / ((r : ℝ) + 2)) (2 / ((r : ℝ) + 4)) := by
    dsimp [δ_0]; rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1 <;> ring
  rwa [heq] at hR_card

end Theorem3_1_Sparse

/-! ## Section 3: Proposition 3.1 — `W_bg^*` Exact Rank-3 Signature `(+, +, -)` & Sharpness at `r = 2` -/

section Prop3_1_WbgStar

/-- Discretized Clique-Capped Bipartite Geometric Star kernel `W_bg^*`:
`part i = 0` encodes `A_0`, `1 ≤ part i < k` encodes `A_j`, and `k ≤ part i` encodes `B`. -/
def wbgStarMat {n : ℕ} (k : ℕ) (part : Fin n → ℕ) (r₀ : ℝ) (i j : Fin n) : ℝ :=
  if part i = 0 ∧ part j = 0 then 1
  else if part i < k ∧ k ≤ part j then r₀ ^ (part i)
  else if k ≤ part i ∧ part j < k then r₀ ^ (part j)
  else 0

/-- Zero-diagonal expected adjacency matrix `M = W_bg^* - diag(W_bg^*)` on `Fin n`. -/
def wbgStarZeroDiag {n : ℕ} (k : ℕ) (part : Fin n → ℕ) (r₀ : ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else wbgStarMat k part r₀ i j

/-- Explicit rank-3 `(+, +, -)` basis functions `(f₁, f₂, f₃)` for `W_bg^*`. -/
noncomputable def wbgF1 {n : ℕ} (part : Fin n → ℕ) (i : Fin n) : ℝ :=
  if part i = 0 then 1 else 0

noncomputable def wbgPsi {n : ℕ} (k : ℕ) (part : Fin n → ℕ) (r₀ : ℝ) (i : Fin n) : ℝ :=
  if part i < k then r₀ ^ (part i) else 0

noncomputable def wbgPhiB {n : ℕ} (k : ℕ) (part : Fin n → ℕ) (i : Fin n) : ℝ :=
  if k ≤ part i then 1 else 0

noncomputable def wbgF2 {n : ℕ} (k : ℕ) (part : Fin n → ℕ) (r₀ : ℝ) (i : Fin n) : ℝ :=
  (wbgPsi k part r₀ i + wbgPhiB k part i) / Real.sqrt 2

noncomputable def wbgF3 {n : ℕ} (k : ℕ) (part : Fin n → ℕ) (r₀ : ℝ) (i : Fin n) : ℝ :=
  (wbgPsi k part r₀ i - wbgPhiB k part i) / Real.sqrt 2

lemma wbgStarMat_eq_rank3 {n : ℕ} {k : ℕ} (hk : 1 ≤ k) (part : Fin n → ℕ) (r₀ : ℝ)
    (i j : Fin n) :
    wbgStarMat k part r₀ i j =
      wbgF1 part i * wbgF1 part j +
      wbgF2 k part r₀ i * wbgF2 k part r₀ j -
      wbgF3 k part r₀ i * wbgF3 k part r₀ j := by
  have hpol : ∀ a b c d : ℝ,
      (a + b) / Real.sqrt 2 * ((c + d) / Real.sqrt 2) -
      (a - b) / Real.sqrt 2 * ((c - d) / Real.sqrt 2) = a * d + b * c := by
    intro a b c d
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; rw [h2]; ring
  dsimp [wbgF2, wbgF3]; rw [add_sub_assoc, hpol]
  unfold wbgStarMat wbgF1 wbgPsi wbgPhiB
  by_cases hik : part i < k <;> by_cases hjk : part j < k
  · have hni : ¬ k ≤ part i := not_le.mpr hik
    have hnj : ¬ k ≤ part j := not_le.mpr hjk
    have hk0 : k ≠ 0 := by omega
    by_cases hi0 : part i = 0 <;> by_cases hj0 : part j = 0 <;> simp [hik, hjk, hni, hnj, hi0, hj0, hk0]
  · have hni : ¬ k ≤ part i := not_le.mpr hik
    have hkj : k ≤ part j := Nat.not_lt.mp hjk
    have hj0 : part j ≠ 0 := by omega
    by_cases hi0 : part i = 0 <;> simp [hik, hjk, hni, hkj, hi0, hj0]
  · have hki : k ≤ part i := Nat.not_lt.mp hik
    have hnj : ¬ k ≤ part j := not_le.mpr hjk
    have hi0 : part i ≠ 0 := by omega
    by_cases hj0 : part j = 0 <;> simp [hik, hjk, hki, hnj, hi0, hj0]
  · have hki : k ≤ part i := Nat.not_lt.mp hik
    have hkj : k ≤ part j := Nat.not_lt.mp hjk
    have hi0 : part i ≠ 0 := by omega
    have hj0 : part j ≠ 0 := by omega
    simp [hik, hjk, hki, hkj, hi0, hj0]

/-- Exact rank-3 `(+, +, -)` quadratic-form decomposition of `W_bg^*`. -/
theorem wbgStarMat_quadForm_rank3 {n : ℕ} {k : ℕ} (hk : 1 ≤ k) (part : Fin n → ℕ) (r₀ : ℝ)
    (x : Fin n → ℝ) :
    quadForm (wbgStarMat k part r₀) x =
      (∑ i : Fin n, wbgF1 part i * x i) ^ 2 +
      (∑ i : Fin n, wbgF2 k part r₀ i * x i) ^ 2 -
      (∑ i : Fin n, wbgF3 k part r₀ i * x i) ^ 2 := by
  have hrank1 : ∀ f : Fin n → ℝ,
      (∑ i : Fin n, ∑ j : Fin n, x i * (f i * f j) * x j) = (∑ i : Fin n, f i * x i) ^ 2 := by
    intro f; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  unfold quadForm
  simp_rw [wbgStarMat_eq_rank3 hk part r₀]
  have hsplit : ∀ i j : Fin n,
      x i * (wbgF1 part i * wbgF1 part j + wbgF2 k part r₀ i * wbgF2 k part r₀ j -
        wbgF3 k part r₀ i * wbgF3 k part r₀ j) * x j =
      x i * (wbgF1 part i * wbgF1 part j) * x j +
      x i * (wbgF2 k part r₀ i * wbgF2 k part r₀ j) * x j -
      x i * (wbgF3 k part r₀ i * wbgF3 k part r₀ j) * x j := fun _ _ => by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, hrank1]

lemma wbgStarZeroDiag_quadForm_eq {n : ℕ} (k : ℕ) (part : Fin n → ℕ) (r₀ : ℝ) (x : Fin n → ℝ) :
    quadForm (wbgStarZeroDiag k part r₀) x =
      quadForm (wbgStarMat k part r₀) x - ∑ i : Fin n, wbgStarMat k part r₀ i i * (x i) ^ 2 := by
  have hdiff : quadForm (wbgStarMat k part r₀) x - quadForm (wbgStarZeroDiag k part r₀) x =
      ∑ i : Fin n, wbgStarMat k part r₀ i i * (x i) ^ 2 := by
    unfold quadForm wbgStarZeroDiag
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin n,
        x i * wbgStarMat k part r₀ i j * x j -
          x i * (if i = j then 0 else wbgStarMat k part r₀ i j) * x j =
        if j = i then wbgStarMat k part r₀ i i * (x i) ^ 2 else 0 := by
      intro j; by_cases hji : j = i
      · subst hji; simp [sq]; ring
      · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
    simp_rw [hterm]; simp
  linarith

/-- **Proposition 3.1(1) (`W_bg^*` Captured at `r = 2`, `λ_3 ≤ 0`)**: both `W_bg^*` and its
zero-diagonal expected adjacency matrix obey `EigenvalueLe _ 2 0` AND `BoundedPosExcessRank _ 2 0 M_bg`. -/
theorem wbgStar_captured_at_r2 {n : ℕ} {k : ℕ} (hk : 1 ≤ k) (part : Fin n → ℕ) (r₀ : ℝ) :
    let M_bg : ℝ := max (∑ i : Fin n, (wbgF1 part i) ^ 2) (∑ i : Fin n, (wbgF2 k part r₀ i) ^ 2)
    EigenvalueLe (wbgStarMat k part r₀) 2 0 ∧
    EigenvalueLe (wbgStarZeroDiag k part r₀) 2 0 ∧
    BoundedPosExcessRank (wbgStarMat k part r₀) 2 0 M_bg ∧
    BoundedPosExcessRank (wbgStarZeroDiag k part r₀) 2 0 M_bg := by
  intro M_bg
  have hdiag_le : ∀ x : Fin n → ℝ,
      quadForm (wbgStarZeroDiag k part r₀) x ≤ quadForm (wbgStarMat k part r₀) x := by
    intro x; rw [wbgStarZeroDiag_quadForm_eq]
    have hnonneg : 0 ≤ ∑ i : Fin n, wbgStarMat k part r₀ i i * (x i) ^ 2 := by
      refine Finset.sum_nonneg (fun i _ => mul_nonneg ?_ (sq_nonneg _))
      unfold wbgStarMat
      by_cases h0 : part i = 0
      · simp [h0]
      · by_cases hik : part i < k
        · simp [h0, hik, not_le.mpr hik]
        · simp [h0, hik]
    linarith
  have horth : ∀ x : Fin n → ℝ,
      (∑ i : Fin n, wbgF1 part i * x i) = 0 →
      (∑ i : Fin n, wbgF2 k part r₀ i * x i) = 0 →
      quadForm (wbgStarMat k part r₀) x ≤ 0 := by
    intro x h1 h2
    have hq := wbgStarMat_quadForm_rank3 hk part r₀ x
    rw [h1, h2] at hq
    nlinarith [sq_nonneg (∑ i, wbgF3 k part r₀ i * x i)]
  have hEigMat : EigenvalueLe (wbgStarMat k part r₀) 2 0 := by
    refine ⟨fun j => if j.val = 0 then wbgF1 part else wbgF2 k part r₀, fun x hx => ?_⟩
    have h0 := hx ⟨0, by omega⟩; have h1 := hx ⟨1, by omega⟩
    simp only [↓reduceIte, Nat.one_ne_zero] at h0 h1
    rw [zero_mul]; exact horth x h0 h1
  have hEigZero : EigenvalueLe (wbgStarZeroDiag k part r₀) 2 0 := by
    rcases hEigMat with ⟨u, hu⟩
    exact ⟨u, fun x hx => le_trans (hdiag_le x) (hu x hx)⟩
  have hM_nonneg : 0 ≤ M_bg :=
    le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_max_left _ _)
  let u : Fin 2 → Fin n → ℝ := fun j i =>
    if M_bg = 0 then 0
    else if j.val = 0 then wbgF1 part i / Real.sqrt M_bg
    else wbgF2 k part r₀ i / Real.sqrt M_bg
  have hu_norm : ∀ j : Fin 2, ∑ i : Fin n, (u j i) ^ 2 ≤ 1 := by
    intro j
    by_cases hM0 : M_bg = 0
    · simp [u, hM0]
    · have hM_pos : 0 < M_bg := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
      have hsqM : (Real.sqrt M_bg) ^ 2 = M_bg := Real.sq_sqrt hM_pos.le
      fin_cases j
      · dsimp only
        have hsimp : ∑ i : Fin n, (u 0 i) ^ 2 = (∑ i : Fin n, (wbgF1 part i) ^ 2) / M_bg := by
          simp only [u, hM0, ↓reduceIte, Fin.val_zero]
          simp_rw [div_pow, hsqM, div_eq_mul_inv]; rw [← Finset.sum_mul, ← div_eq_mul_inv]
        change ∑ i : Fin n, (u 0 i) ^ 2 ≤ 1
        rw [hsimp, div_le_one hM_pos]; exact le_max_left _ _
      · dsimp only
        have hsimp : ∑ i : Fin n, (u 1 i) ^ 2 = (∑ i : Fin n, (wbgF2 k part r₀ i) ^ 2) / M_bg := by
          simp only [u, hM0, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
          simp_rw [div_pow, hsqM, div_eq_mul_inv]; rw [← Finset.sum_mul, ← div_eq_mul_inv]
        change ∑ i : Fin n, (u 1 i) ^ 2 ≤ 1
        rw [hsimp, div_le_one hM_pos]; exact le_max_right _ _
  have hbound_mat : ∀ x : Fin n → ℝ,
      quadForm (wbgStarMat k part r₀) x ≤ 0 * (∑ i : Fin n, (x i) ^ 2) +
        M_bg * ∑ j : Fin 2, (∑ i : Fin n, u j i * x i) ^ 2 := by
    intro x
    have hq : quadForm (wbgStarMat k part r₀) x ≤
        (∑ i : Fin n, wbgF1 part i * x i) ^ 2 + (∑ i : Fin n, wbgF2 k part r₀ i * x i) ^ 2 := by
      rw [wbgStarMat_quadForm_rank3 hk part r₀ x]
      nlinarith [sq_nonneg (∑ i, wbgF3 k part r₀ i * x i)]
    by_cases hM0 : M_bg = 0
    · have h10 : ∑ i : Fin n, (wbgF1 part i) ^ 2 = 0 :=
        le_antisymm (by linarith [le_max_left (∑ i, (wbgF1 part i) ^ 2) (∑ i, (wbgF2 k part r₀ i) ^ 2)])
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have h20 : ∑ i : Fin n, (wbgF2 k part r₀ i) ^ 2 = 0 :=
        le_antisymm (by linarith [le_max_right (∑ i, (wbgF1 part i) ^ 2) (∑ i, (wbgF2 k part r₀ i) ^ 2)])
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (wbgF1 part) x
      have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (wbgF2 k part r₀) x
      rw [h10, zero_mul] at hcs1; rw [h20, zero_mul] at hcs2
      simp only [hM0, zero_mul, add_zero]; linarith
    · have hM_pos : 0 < M_bg := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
      have hsqM : (Real.sqrt M_bg) ^ 2 = M_bg := Real.sq_sqrt hM_pos.le
      rw [Fin.sum_univ_two]
      have hs0 : (∑ i : Fin n, u 0 i * x i) ^ 2 = (∑ i : Fin n, wbgF1 part i * x i) ^ 2 / M_bg := by
        have : ∑ i : Fin n, u 0 i * x i = (∑ i : Fin n, wbgF1 part i * x i) / Real.sqrt M_bg := by
          simp only [u, hM0, ↓reduceIte, Fin.val_zero]
          simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]; rw [← Finset.sum_mul, ← div_eq_mul_inv]
        rw [this, div_pow, hsqM]
      have hs1 : (∑ i : Fin n, u 1 i * x i) ^ 2 = (∑ i : Fin n, wbgF2 k part r₀ i * x i) ^ 2 / M_bg := by
        have : ∑ i : Fin n, u 1 i * x i = (∑ i : Fin n, wbgF2 k part r₀ i * x i) / Real.sqrt M_bg := by
          simp only [u, hM0, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
          simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]; rw [← Finset.sum_mul, ← div_eq_mul_inv]
        rw [this, div_pow, hsqM]
      rw [hs0, hs1, zero_mul, zero_add]
      have hrhs : M_bg * ((∑ i, wbgF1 part i * x i) ^ 2 / M_bg +
          (∑ i, wbgF2 k part r₀ i * x i) ^ 2 / M_bg) =
          (∑ i, wbgF1 part i * x i) ^ 2 + (∑ i, wbgF2 k part r₀ i * x i) ^ 2 := by
        field_simp [hM_pos.ne']
      linarith
  exact ⟨hEigMat, hEigZero, ⟨u, hu_norm, hbound_mat⟩,
    ⟨u, hu_norm, fun x => le_trans (hdiag_le x) (hbound_mat x)⟩⟩

/-- Helper: any 2D strictly positive-definite subspace forbids `EigenvalueLe A 1 0` (`r = 1` fails). -/
lemma not_eigenvalueLe_one_of_pos2D {n : ℕ} (A : Fin n → Fin n → ℝ)
    {v₁ v₂ : Fin n → ℝ}
    (hpos : ∀ α γ : ℝ, (α ≠ 0 ∨ γ ≠ 0) → 0 < quadForm A (fun i => α * v₁ i + γ * v₂ i)) :
    ¬ EigenvalueLe A 1 0 := by
  rintro ⟨u, hu⟩
  set p₁ : ℝ := ∑ i : Fin n, u 0 i * v₁ i
  set p₂ : ℝ := ∑ i : Fin n, u 0 i * v₂ i
  by_cases hp1 : p₁ = 0
  · have hq0 := hu (fun i => 1 * v₁ i + 0 * v₂ i) (fun j => by
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      simpa [p₁] using hp1)
    have hgt := hpos 1 0 (Or.inl one_ne_zero)
    rw [zero_mul] at hq0; linarith
  · have hq0 := hu (fun i => (-p₂) * v₁ i + p₁ * v₂ i) (fun j => by
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      have hlin : ∑ i : Fin n, u 0 i * ((-p₂) * v₁ i + p₁ * v₂ i) =
          (-p₂) * p₁ + p₁ * p₂ := by
        have ht : ∀ i : Fin n, u 0 i * ((-p₂) * v₁ i + p₁ * v₂ i) =
            (-p₂) * (u 0 i * v₁ i) + p₁ * (u 0 i * v₂ i) := fun _ => by ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      rw [hlin]; ring)
    have hgt := hpos (-p₂) p₁ (Or.inr hp1)
    rw [zero_mul] at hq0; linarith

/-- **Proposition 3.1(2a) (Exact `(+, +, -)` Signature of `W_bg^*` & Sharpness of `r = 2`).** -/
theorem wbgStar_exact_signature_2pos_1neg {n : ℕ} {k : ℕ} (hk : 2 ≤ k) (part : Fin n → ℕ)
    {r₀ : ℝ} (hr0 : 0 < r₀)
    (hA0 : ∃ i : Fin n, part i = 0)
    (hA1 : ∃ i : Fin n, 1 ≤ part i ∧ part i < k)
    (hB : ∃ i : Fin n, k ≤ part i) :
    (∃ (v₁ v₂ v₃ : Fin n → ℝ),
      (∀ α γ : ℝ, (α ≠ 0 ∨ γ ≠ 0) →
        0 < quadForm (wbgStarMat k part r₀) (fun i => α * v₁ i + γ * v₂ i)) ∧
      quadForm (wbgStarMat k part r₀) v₃ < 0) ∧
    ¬ EigenvalueLe (wbgStarMat k part r₀) 1 0 := by
  let e₁ : Fin n → ℝ := wbgF1 part
  let e₂ : Fin n → ℝ := fun i => if 1 ≤ part i ∧ part i < k then r₀ ^ (part i) else 0
  let e₃ : Fin n → ℝ := wbgPhiB k part
  set a2 : ℝ := ∑ i : Fin n, (e₁ i) ^ 2
  set s2 : ℝ := ∑ i : Fin n, (e₂ i) ^ 2
  set c2 : ℝ := ∑ i : Fin n, (e₃ i) ^ 2
  have ha2_pos : 0 < a2 := by
    rcases hA0 with ⟨i₀, hi₀⟩
    have hle := Finset.single_le_sum (f := fun i => (e₁ i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
    have hval : (e₁ i₀) ^ 2 = 1 := by simp [e₁, wbgF1, hi₀]
    linarith
  have hs2_pos : 0 < s2 := by
    rcases hA1 with ⟨i₁, hi₁⟩
    have hle := Finset.single_le_sum (f := fun i => (e₂ i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₁)
    have hval : 0 < (e₂ i₁) ^ 2 := by simp only [e₂, hi₁, and_self, ↓reduceIte]; positivity
    linarith
  have hc2_pos : 0 < c2 := by
    rcases hB with ⟨iB, hiB⟩
    have hle := Finset.single_le_sum (f := fun i => (e₃ i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ iB)
    have hval : (e₃ iB) ^ 2 = 1 := by simp [e₃, wbgPhiB, hiB]
    linarith
  have hq_lin : ∀ u v w : ℝ,
      quadForm (wbgStarMat k part r₀) (fun i => u * e₁ i + v * e₂ i + w * e₃ i) =
        (u * a2) ^ 2 + 2 * (u * a2 + v * s2) * (w * c2) := by
    intro u v w
    rw [wbgStarMat_quadForm_rank3 (by omega) part r₀]
    have hF1 : ∑ i : Fin n, wbgF1 part i * (u * e₁ i + v * e₂ i + w * e₃ i) = u * a2 := by
      have hterm : ∀ i : Fin n, wbgF1 part i * (u * e₁ i + v * e₂ i + w * e₃ i) = u * (e₁ i) ^ 2 := by
        intro i; dsimp [e₁, e₂, e₃, wbgF1, wbgPhiB]
        by_cases h0 : part i = 0
        · simp [h0, show ¬ k ≤ 0 by omega]
        · simp [h0]
      simp_rw [hterm, ← Finset.mul_sum]; rfl
    have hPsi : ∑ i : Fin n, wbgPsi k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
        u * a2 + v * s2 := by
      have hterm : ∀ i : Fin n,
          wbgPsi k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
            u * (e₁ i) ^ 2 + v * (e₂ i) ^ 2 := by
        intro i; dsimp [e₁, e₂, e₃, wbgF1, wbgPsi, wbgPhiB]
        by_cases h0 : part i = 0
        · simp [h0, show 0 < k by omega, show ¬ k ≤ 0 by omega]
        · by_cases hik : part i < k
          · have h1 : 1 ≤ part i := by omega
            simp [h0, hik, h1, not_le.mpr hik, sq]; ring
          · simp [h0, hik]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hPhiB : ∑ i : Fin n, wbgPhiB k part i * (u * e₁ i + v * e₂ i + w * e₃ i) = w * c2 := by
      have hterm : ∀ i : Fin n, wbgPhiB k part i * (u * e₁ i + v * e₂ i + w * e₃ i) = w * (e₃ i) ^ 2 := by
        intro i; dsimp [e₁, e₂, e₃, wbgF1, wbgPhiB]
        by_cases hki : k ≤ part i
        · have h0 : part i ≠ 0 := by omega
          have hlt : ¬ part i < k := not_lt.mpr hki
          simp [hki, h0, hlt]
        · simp [hki]
      simp_rw [hterm, ← Finset.mul_sum]; rfl
    have hF2 : ∑ i : Fin n, wbgF2 k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
        (u * a2 + v * s2 + w * c2) / Real.sqrt 2 := by
      have : ∀ i : Fin n, wbgF2 k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
          (wbgPsi k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) +
            wbgPhiB k part i * (u * e₁ i + v * e₂ i + w * e₃ i)) * (Real.sqrt 2)⁻¹ := by
        intro i; dsimp [wbgF2]; rw [div_eq_mul_inv]; ring
      simp_rw [this, ← Finset.sum_mul, Finset.sum_add_distrib, hPsi, hPhiB, ← div_eq_mul_inv]
    have hF3 : ∑ i : Fin n, wbgF3 k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
        (u * a2 + v * s2 - w * c2) / Real.sqrt 2 := by
      have : ∀ i : Fin n, wbgF3 k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
          (wbgPsi k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) -
            wbgPhiB k part i * (u * e₁ i + v * e₂ i + w * e₃ i)) * (Real.sqrt 2)⁻¹ := by
        intro i; dsimp [wbgF3]; rw [div_eq_mul_inv]; ring
      simp_rw [this, ← Finset.sum_mul, Finset.sum_sub_distrib, hPsi, hPhiB, ← div_eq_mul_inv]
    rw [hF1, hF2, hF3, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hpos2D : ∀ α γ : ℝ, (α ≠ 0 ∨ γ ≠ 0) →
      0 < quadForm (wbgStarMat k part r₀) (fun i => α * e₁ i + γ * ((c2 / s2) * e₂ i + e₃ i)) := by
    intro α γ hne
    have hfun : (fun i => α * e₁ i + γ * ((c2 / s2) * e₂ i + e₃ i)) =
        (fun i => α * e₁ i + (γ * (c2 / s2)) * e₂ i + γ * e₃ i) := by funext i; ring
    rw [hfun, hq_lin α (γ * (c2 / s2)) γ]
    have hcancel : γ * (c2 / s2) * s2 = γ * c2 := by field_simp [hs2_pos.ne']
    have hsq_id : (α * a2) ^ 2 + 2 * (α * a2 + γ * (c2 / s2) * s2) * (γ * c2) =
        (α * a2 + γ * c2) ^ 2 + (γ * c2) ^ 2 := by rw [hcancel]; ring
    rw [hsq_id]
    rcases hne with hα | hγ
    · by_cases hγ0 : γ = 0
      · subst hγ0; nlinarith [sq_pos_of_ne_zero (mul_ne_zero hα ha2_pos.ne')]
      · nlinarith [sq_nonneg (α * a2 + γ * c2), sq_pos_of_ne_zero (mul_ne_zero hγ0 hc2_pos.ne')]
    · nlinarith [sq_nonneg (α * a2 + γ * c2), sq_pos_of_ne_zero (mul_ne_zero hγ hc2_pos.ne')]
  have hneg : quadForm (wbgStarMat k part r₀) (fun i => -e₂ i + e₃ i) < 0 := by
    have hfun : (fun i => -e₂ i + e₃ i) = (fun i => 0 * e₁ i + (-1) * e₂ i + 1 * e₃ i) := by
      funext i; ring
    rw [hfun, hq_lin 0 (-1) 1]; nlinarith
  exact ⟨⟨e₁, fun i => (c2 / s2) * e₂ i + e₃ i, fun i => -e₂ i + e₃ i, hpos2D, hneg⟩,
    not_eigenvalueLe_one_of_pos2D _ hpos2D⟩

/-- **Proposition 3.1(2b) (Exact `(+, +, -)` Signature of Zero-Diagonal `M = W_bg^* - diag(W_bg^*)`):**
For `|A_0| ≥ 3`, `A_1..A_{k-1}` nonempty, `B` nonempty, `r₀ > 0`, proves `λ_2(M) > 0` (`r = 1`
strictly fails on `M`!) and `λ_min(M) < 0`! -/
theorem wbgStarZeroDiag_exact_signature_2pos_1neg {n : ℕ} {k : ℕ} (hk : 2 ≤ k) (part : Fin n → ℕ)
    {r₀ : ℝ} (hr0 : 0 < r₀)
    (hA0_ge3 : 3 ≤ (Finset.univ.filter (fun i : Fin n => part i = 0)).card)
    (hA1 : ∃ i : Fin n, 1 ≤ part i ∧ part i < k)
    (hB : ∃ i : Fin n, k ≤ part i) :
    (∃ (v₁ v₂ v₃ : Fin n → ℝ),
      (∀ α γ : ℝ, (α ≠ 0 ∨ γ ≠ 0) →
        0 < quadForm (wbgStarZeroDiag k part r₀) (fun i => α * v₁ i + γ * v₂ i)) ∧
      quadForm (wbgStarZeroDiag k part r₀) v₃ < 0) ∧
    ¬ EigenvalueLe (wbgStarZeroDiag k part r₀) 1 0 := by
  let e₁ : Fin n → ℝ := wbgF1 part
  let e₂ : Fin n → ℝ := fun i => if 1 ≤ part i ∧ part i < k then r₀ ^ (part i) else 0
  let e₃ : Fin n → ℝ := wbgPhiB k part
  set a2 : ℝ := ∑ i : Fin n, (e₁ i) ^ 2
  set s2 : ℝ := ∑ i : Fin n, (e₂ i) ^ 2
  set c2 : ℝ := ∑ i : Fin n, (e₃ i) ^ 2
  have ha2_eq : a2 = ((Finset.univ.filter (fun i : Fin n => part i = 0)).card : ℝ) := by
    dsimp [a2, e₁, wbgF1]
    have ht : ∀ i : Fin n, (if part i = 0 then (1 : ℝ) else 0) ^ 2 = if part i = 0 then 1 else 0 := by
      intro i; split_ifs <;> norm_num
    simp_rw [ht, Finset.sum_boole]
  have ha2_ge3 : (3 : ℝ) ≤ a2 := by rw [ha2_eq]; exact_mod_cast hA0_ge3
  have hs2_pos : 0 < s2 := by
    rcases hA1 with ⟨i₁, hi₁⟩
    have hle := Finset.single_le_sum (f := fun i => (e₂ i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₁)
    have hval : 0 < (e₂ i₁) ^ 2 := by simp only [e₂, hi₁, and_self, ↓reduceIte]; positivity
    linarith
  have hc2_pos : 0 < c2 := by
    rcases hB with ⟨iB, hiB⟩
    have hle := Finset.single_le_sum (f := fun i => (e₃ i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ iB)
    have hval : (e₃ iB) ^ 2 = 1 := by simp [e₃, wbgPhiB, hiB]
    linarith
  have hdiag_val : ∀ i : Fin n, wbgStarMat k part r₀ i i = if part i = 0 then 1 else 0 := by
    intro i; unfold wbgStarMat
    by_cases h0 : part i = 0
    · simp [h0]
    · by_cases hik : part i < k
      · simp [h0, hik, not_le.mpr hik]
      · simp [h0, hik]
  have hq_lin : ∀ u v w : ℝ,
      quadForm (wbgStarZeroDiag k part r₀) (fun i => u * e₁ i + v * e₂ i + w * e₃ i) =
        (u * a2) ^ 2 + 2 * (u * a2 + v * s2) * (w * c2) - u ^ 2 * a2 := by
    intro u v w
    rw [wbgStarZeroDiag_quadForm_eq]
    -- Compute W_bg^* quadratic form
    have hmat : quadForm (wbgStarMat k part r₀) (fun i => u * e₁ i + v * e₂ i + w * e₃ i) =
        (u * a2) ^ 2 + 2 * (u * a2 + v * s2) * (w * c2) := by
      rw [wbgStarMat_quadForm_rank3 (by omega) part r₀]
      have hF1 : ∑ i : Fin n, wbgF1 part i * (u * e₁ i + v * e₂ i + w * e₃ i) = u * a2 := by
        have ht : ∀ i : Fin n, wbgF1 part i * (u * e₁ i + v * e₂ i + w * e₃ i) = u * (e₁ i) ^ 2 := by
          intro i; dsimp [e₁, e₂, e₃, wbgF1, wbgPhiB]
          by_cases h0 : part i = 0
          · simp [h0, show ¬ k ≤ 0 by omega]
          · simp [h0]
        simp_rw [ht, ← Finset.mul_sum]; rfl
      have hPsi : ∑ i : Fin n, wbgPsi k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
          u * a2 + v * s2 := by
        have ht : ∀ i : Fin n,
            wbgPsi k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
              u * (e₁ i) ^ 2 + v * (e₂ i) ^ 2 := by
          intro i; dsimp [e₁, e₂, e₃, wbgF1, wbgPsi, wbgPhiB]
          by_cases h0 : part i = 0
          · simp [h0, show 0 < k by omega, show ¬ k ≤ 0 by omega]
          · by_cases hik : part i < k
            · have h1 : 1 ≤ part i := by omega
              simp [h0, hik, h1, not_le.mpr hik, sq]; ring
            · simp [h0, hik]
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      have hPhiB : ∑ i : Fin n, wbgPhiB k part i * (u * e₁ i + v * e₂ i + w * e₃ i) = w * c2 := by
        have ht : ∀ i : Fin n, wbgPhiB k part i * (u * e₁ i + v * e₂ i + w * e₃ i) = w * (e₃ i) ^ 2 := by
          intro i; dsimp [e₁, e₂, e₃, wbgF1, wbgPhiB]
          by_cases hki : k ≤ part i
          · have h0 : part i ≠ 0 := by omega
            have hlt : ¬ part i < k := not_lt.mpr hki
            simp [hki, h0, hlt]
          · simp [hki]
        simp_rw [ht, ← Finset.mul_sum]; rfl
      have hF2 : ∑ i : Fin n, wbgF2 k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
          (u * a2 + v * s2 + w * c2) / Real.sqrt 2 := by
        have : ∀ i : Fin n, wbgF2 k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
            (wbgPsi k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) +
              wbgPhiB k part i * (u * e₁ i + v * e₂ i + w * e₃ i)) * (Real.sqrt 2)⁻¹ := by
          intro i; dsimp [wbgF2]; rw [div_eq_mul_inv]; ring
        simp_rw [this, ← Finset.sum_mul, Finset.sum_add_distrib, hPsi, hPhiB, ← div_eq_mul_inv]
      have hF3 : ∑ i : Fin n, wbgF3 k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
          (u * a2 + v * s2 - w * c2) / Real.sqrt 2 := by
        have : ∀ i : Fin n, wbgF3 k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) =
            (wbgPsi k part r₀ i * (u * e₁ i + v * e₂ i + w * e₃ i) -
              wbgPhiB k part i * (u * e₁ i + v * e₂ i + w * e₃ i)) * (Real.sqrt 2)⁻¹ := by
          intro i; dsimp [wbgF3]; rw [div_eq_mul_inv]; ring
        simp_rw [this, ← Finset.sum_mul, Finset.sum_sub_distrib, hPsi, hPhiB, ← div_eq_mul_inv]
      rw [hF1, hF2, hF3, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    have hdiag : ∑ i : Fin n, wbgStarMat k part r₀ i i * (u * e₁ i + v * e₂ i + w * e₃ i) ^ 2 =
        u ^ 2 * a2 := by
      have ht : ∀ i : Fin n, wbgStarMat k part r₀ i i * (u * e₁ i + v * e₂ i + w * e₃ i) ^ 2 =
          u ^ 2 * (e₁ i) ^ 2 := by
        intro i; rw [hdiag_val]; dsimp [e₁, e₂, e₃, wbgF1, wbgPhiB]
        by_cases h0 : part i = 0
        · simp [h0, show ¬ k ≤ 0 by omega]
        · simp [h0]
      simp_rw [ht, ← Finset.mul_sum]; rfl
    rw [hmat, hdiag]
  have hpos2D : ∀ α γ : ℝ, (α ≠ 0 ∨ γ ≠ 0) →
      0 < quadForm (wbgStarZeroDiag k part r₀) (fun i => α * e₁ i + γ * ((c2 / s2) * e₂ i + e₃ i)) := by
    intro α γ hne
    have hfun : (fun i => α * e₁ i + γ * ((c2 / s2) * e₂ i + e₃ i)) =
        (fun i => α * e₁ i + (γ * (c2 / s2)) * e₂ i + γ * e₃ i) := by funext i; ring
    rw [hfun, hq_lin α (γ * (c2 / s2)) γ]
    have hcancel : γ * (c2 / s2) * s2 = γ * c2 := by field_simp [hs2_pos.ne']
    have hmul_id : (a2 - 1) * ((α * a2) ^ 2 + 2 * (α * a2 + γ * (c2 / s2) * s2) * (γ * c2) - α ^ 2 * a2) =
        a2 * (α * (a2 - 1) + γ * c2) ^ 2 + (a2 - 2) * (γ * c2) ^ 2 := by
      rw [hcancel]; ring
    have hrhs_pos : 0 < a2 * (α * (a2 - 1) + γ * c2) ^ 2 + (a2 - 2) * (γ * c2) ^ 2 := by
      rcases hne with hα | hγ
      · by_cases hγ0 : γ = 0
        · subst hγ0
          have h1 : α * (a2 - 1) ≠ 0 := mul_ne_zero hα (by linarith)
          nlinarith [sq_pos_of_ne_zero h1]
        · have h1 : γ * c2 ≠ 0 := mul_ne_zero hγ0 hc2_pos.ne'
          nlinarith [sq_nonneg (α * (a2 - 1) + γ * c2), sq_pos_of_ne_zero h1]
      · have h1 : γ * c2 ≠ 0 := mul_ne_zero hγ hc2_pos.ne'
        nlinarith [sq_nonneg (α * (a2 - 1) + γ * c2), sq_pos_of_ne_zero h1]
    nlinarith
  have hneg : quadForm (wbgStarZeroDiag k part r₀) (fun i => -e₂ i + e₃ i) < 0 := by
    have hfun : (fun i => -e₂ i + e₃ i) = (fun i => 0 * e₁ i + (-1) * e₂ i + 1 * e₃ i) := by
      funext i; ring
    rw [hfun, hq_lin 0 (-1) 1]; nlinarith
  exact ⟨⟨e₁, fun i => (c2 / s2) * e₂ i + e₃ i, fun i => -e₂ i + e₃ i, hpos2D, hneg⟩,
    not_eigenvalueLe_one_of_pos2D _ hpos2D⟩

end Prop3_1_WbgStar

/-! ## Section 4: Gate 2 Structural Lemmas (`Lemmas G2.1–G2.4`) -/

section Gate2_Lemmas

/-- Any function `f : Fin m → ℝ` can be sorted into nonincreasing order by a permutation `σ`. -/
lemma exists_antitone_perm : ∀ {m : ℕ} (f : Fin m → ℝ),
    ∃ σ : Equiv.Perm (Fin m), ∀ i j : Fin m, i ≤ j → f (σ j) ≤ f (σ i)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | m + 1, f => by
    classical
    rcases Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1))) f Finset.univ_nonempty with
      ⟨imax, _, himax⟩
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 imax
    let g : Fin m → ℝ := fun k => f (τ k.succ)
    rcases exists_antitone_perm g with ⟨ρ, hρ⟩
    let ρ' : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.cases 0 (fun k => (ρ k).succ)
        invFun := Fin.cases 0 (fun k => (ρ.symm k).succ)
        left_inv := fun i => Fin.cases (by simp) (fun k => by simp) i
        right_inv := fun i => Fin.cases (by simp) (fun k => by simp) i }
    refine ⟨ρ'.trans τ, fun i j => ?_⟩
    refine Fin.cases ?_ ?_ i
    · intro _
      simp only [Equiv.trans_apply, ρ', Equiv.coe_fn_mk, Fin.cases_zero, τ, Equiv.swap_apply_left]
      exact himax _ (Finset.mem_univ _)
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro h0; exact absurd h0 (by simp)
      · intro j' hij'
        have hle : i' ≤ j' := Fin.succ_le_succ_iff.mp hij'
        simpa [ρ', g] using hρ i' j' hle

/-- Exact `powersetCard` cross-edge averaging: for `1 ≤ k ≤ |T|`, some `B' ⊆ T` of size `k`
achieves at least `(k / |T|) * ∑_{i ∈ A, j ∈ T} adjMat G' i j`. -/
lemma powersetCard_exists_ge_avg {m : ℕ} (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    (A T : Finset (Fin m)) {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T.card) :
    ∃ B' ∈ T.powersetCard k,
      ((k : ℝ) / (T.card : ℝ)) * (∑ i ∈ A, ∑ j ∈ T, adjMat G' i j) ≤
        ∑ i ∈ A, ∑ j ∈ B', adjMat G' i j := by
  classical
  have hT_pos : 0 < T.card := lt_of_lt_of_le hk1 hkT
  have hchoose_pos : 0 < Nat.choose T.card k := Nat.choose_pos hkT
  have hne : (T.powersetCard k).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_powersetCard]; exact hchoose_pos)
  have hsum_all : ∑ B' ∈ T.powersetCard k, ∑ i ∈ A, ∑ j ∈ B', adjMat G' i j =
      (Nat.choose T.card k : ℝ) * (((k : ℝ) / (T.card : ℝ)) * ∑ i ∈ A, ∑ j ∈ T, adjMat G' i j) := by
    have hinner : ∀ B' ∈ T.powersetCard k,
        (∑ i ∈ A, ∑ j ∈ B', adjMat G' i j) =
          ∑ i ∈ A, ∑ j ∈ T, if j ∈ B' then adjMat G' i j else 0 := by
      intro B' hB'
      have hsub : B' ⊆ T := (Finset.mem_powersetCard.mp hB').1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    calc ∑ B' ∈ T.powersetCard k, ∑ i ∈ A, ∑ j ∈ B', adjMat G' i j
        = ∑ B' ∈ T.powersetCard k, ∑ i ∈ A, ∑ j ∈ T, if j ∈ B' then adjMat G' i j else 0 :=
          Finset.sum_congr rfl hinner
      _ = ∑ i ∈ A, ∑ B' ∈ T.powersetCard k, ∑ j ∈ T, if j ∈ B' then adjMat G' i j else 0 :=
          Finset.sum_comm
      _ = ∑ i ∈ A, ∑ j ∈ T, ∑ B' ∈ T.powersetCard k, if j ∈ B' then adjMat G' i j else 0 :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ i ∈ A, ∑ j ∈ T, (Nat.choose (T.card - 1) (k - 1) : ℝ) * adjMat G' i j := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j hj => ?_))
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_powersetCard_mem T hj hk1]
      _ = (Nat.choose (T.card - 1) (k - 1) : ℝ) * ∑ i ∈ A, ∑ j ∈ T, adjMat G' i j := by
          simp_rw [← Finset.mul_sum]
      _ = (Nat.choose T.card k : ℝ) * (((k : ℝ) / (T.card : ℝ)) * ∑ i ∈ A, ∑ j ∈ T, adjMat G' i j) := by
          rw [choose_sub_one_cast hk1 hkT]; ring
  by_contra hnone
  push Not at hnone
  have hlt := Finset.sum_lt_sum_of_nonempty hne hnone
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul] at hlt
  linarith

/-- Elementary telescoping harmonic-power bound: for `α ∈ (0, 1)` and `m : ℕ`,
`∑_{i=1}^m i^{α - 1} ≤ m^α / α` (using only Young's inequality — zero integrals!). -/
lemma sum_rpow_sub_one_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ (α - 1) ≤ ((m : ℝ) ^ α) / α := by
  have hstep : ∀ i : ℕ, α * ((i + 1 : ℕ) : ℝ) ^ (α - 1) ≤
      ((i + 1 : ℕ) : ℝ) ^ α - (i : ℝ) ^ α := by
    intro i
    cases i with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow,
        Real.zero_rpow hα0.ne', sub_zero, mul_one]
      exact hα1.le
    | succ k =>
      set n : ℝ := ((k + 2 : ℕ) : ℝ)
      have hn_pos : 0 < n := by dsimp [n]; positivity
      have h1n_nonneg : 0 ≤ 1 - 1 / n := by
        have : (1 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
        rw [sub_nonneg, div_le_one hn_pos]; exact this
      have hyoung := Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith : 0 ≤ 1 - α)
        h1n_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by ring)
      rw [Real.one_rpow, mul_one, mul_one] at hyoung
      have hmul := mul_le_mul_of_nonneg_left hyoung (Real.rpow_pos_of_pos hn_pos α).le
      have hlhs : n ^ α * (1 - 1 / n) ^ α = ((k + 1 : ℕ) : ℝ) ^ α := by
        rw [← Real.mul_rpow hn_pos.le h1n_nonneg]
        congr 1; dsimp [n]; field_simp [hn_pos.ne']; push_cast; ring
      have hrhs : n ^ α * (α * (1 - 1 / n) + (1 - α)) = n ^ α - α * n ^ (α - 1) := by
        have hsplit : n ^ α = n ^ (α - 1) * n := by
          rw [← Real.rpow_add_one hn_pos.ne']; congr 1; ring
        have hdiv : n ^ α / n = n ^ (α - 1) := by rw [hsplit, mul_div_cancel_right₀ _ hn_pos.ne']
        calc n ^ α * (α * (1 - 1 / n) + (1 - α))
            = n ^ α - α * (n ^ α / n) := by ring
          _ = n ^ α - α * n ^ (α - 1) := by rw [hdiv]
      rw [hlhs, hrhs] at hmul
      change α * n ^ (α - 1) ≤ n ^ α - ((k + 1 : ℕ) : ℝ) ^ α
      linarith
  have htel : ∑ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ) ^ α - (i : ℝ) ^ α) = (m : ℝ) ^ α := by
    have h := Finset.sum_range_sub (fun i : ℕ => (i : ℝ) ^ α) m
    rw [Nat.cast_zero, Real.zero_rpow hα0.ne', sub_zero] at h
    exact h
  have hsum : α * ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ (α - 1) ≤ (m : ℝ) ^ α := by
    rw [Finset.mul_sum, ← htel]
    exact Finset.sum_le_sum (fun i _ => hstep i)
  exact (le_div_iff₀ hα0).mpr (by linarith)

/-- **Lemma 3.2 (`Lemma G2.1` — 5-Line All-Scale Spectral Radius Bound):**
If `G'` on `m ≥ 2` vertices with `p' > 0` obeys `(AC)` at `E > 2`, then
`xᵀ A x ≤ (4 / √(1 - 2 / E)) * m * p' * ‖x‖₂²` for all `x ∈ ℝᵐ`. -/
theorem lemma_g2_1_spectral_radius {m : ℕ} (hm : 2 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {E : ℝ} (hE : 2 < E)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ E)
    (x : Fin m → ℝ) :
    quadForm (adjMat G') x ≤
      (4 / Real.sqrt (1 - 2 / E)) * (m : ℝ) * combDensity G' Finset.univ * ∑ i : Fin m, (x i) ^ 2 := by
  classical
  set p' : ℝ := combDensity G' Finset.univ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hE_pos : 0 < E := by linarith
  have h12E_pos : 0 < 1 - 2 / E := by rw [sub_pos, div_lt_one hE_pos]; exact hE
  -- Step 1: Replace x by nonincreasing nonnegative permutation v
  rcases exists_antitone_perm (fun i => |x i|) with ⟨σ, hσ⟩
  let v : Fin m → ℝ := fun k => |x (σ k)|
  have hv_nonneg : ∀ k : Fin m, 0 ≤ v k := fun k => abs_nonneg _
  have hv_anti : ∀ k₁ k₂ : Fin m, k₁ ≤ k₂ → v k₂ ≤ v k₁ := hσ
  have hv_norm : ∑ k : Fin m, (v k) ^ 2 = ∑ i : Fin m, (x i) ^ 2 := by
    calc ∑ k : Fin m, |x (σ k)| ^ 2
        = ∑ k : Fin m, (x (σ k)) ^ 2 := Finset.sum_congr rfl (fun _ _ => sq_abs _)
      _ = ∑ i : Fin m, (x i) ^ 2 := Equiv.sum_comp σ (fun i => (x i) ^ 2)
  have hq_le_v : quadForm (adjMat G') x ≤ ∑ i : Fin m, ∑ j : Fin m, v i * adjMat G' (σ i) (σ j) * v j := by
    unfold quadForm
    have h1 : ∑ i : Fin m, ∑ j : Fin m, x i * adjMat G' i j * x j ≤
        ∑ i : Fin m, ∑ j : Fin m, |x i| * adjMat G' i j * |x j| := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      have h0 := adjMat_nonneg G' i j
      calc x i * adjMat G' i j * x j
          ≤ |x i * adjMat G' i j * x j| := le_abs_self _
        _ = |x i| * adjMat G' i j * |x j| := by rw [abs_mul, abs_mul, abs_of_nonneg h0]
    have h2 : ∑ i : Fin m, ∑ j : Fin m, |x i| * adjMat G' i j * |x j| =
        ∑ i : Fin m, ∑ j : Fin m, v i * adjMat G' (σ i) (σ j) * v j := by
      rw [← Equiv.sum_comp σ (fun i => ∑ j : Fin m, |x i| * adjMat G' i j * |x j|)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact (Equiv.sum_comp σ (fun j => |x (σ i)| * adjMat G' (σ i) j * |x j|)).symm
    linarith
  -- Step 2: Prefix-pair bound on P(t) = {σ a | a.val < t}
  let P : ℕ → Finset (Fin m) := fun t => Finset.univ.filter (fun i : Fin m => (σ.symm i).val < t)
  have hP_card : ∀ t ≤ m, (P t).card = t := by
    intro t ht
    have hbij : (P t).card = (Finset.univ.filter (fun a : Fin m => a.val < t)).card := by
      refine Finset.card_bij (fun i _ => σ.symm i) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact σ.symm.injective h
      · intro a ha; exact ⟨σ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp ha).2⟩, by simp⟩
    rw [hbij]
    have hbij2 : (Finset.univ.filter (fun a : Fin m => a.val < t)).card = (Finset.range t).card := by
      refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
      · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
      · intro a₁ _ a₂ _ h; exact Fin.ext h
      · intro b hb; have hlt := Finset.mem_range.mp hb
        exact ⟨⟨b, lt_of_lt_of_le hlt ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hbij2, Finset.card_range]
  have hprefix : ∀ k ℓ : ℕ, 1 ≤ k → k ≤ ℓ → ℓ ≤ m →
      ∑ i ∈ P k, ∑ j ∈ P ℓ, adjMat G' i j ≤
        2 * p' * (m : ℝ) ^ (1 / E) * (k : ℝ) ^ (1 - 1 / E) * (ℓ : ℝ) := by
    intro k ℓ hk1 hkℓ hℓm
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hP_sub : P k ⊆ P ℓ := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hkℓ⟩
    have hde_le : ∀ S : Finset (Fin m), 1 ≤ S.card →
        (doubleEdgeCount G' S : ℝ) ≤ p' * (m : ℝ) ^ (1 / E) * (S.card : ℝ) ^ (2 - 1 / E) := by
      intro S hS1
      by_cases hS2 : 2 ≤ S.card
      · have hcap := hac S (Finset.subset_univ S) hS2
        rw [Finset.card_univ, Fintype.card_fin] at hcap
        have hSpos : (0 : ℝ) < (S.card : ℝ) := by positivity
        have h1 : (doubleEdgeCount G' S : ℝ) ≤ p' * ((m : ℝ) / (S.card : ℝ)) ^ (1 / E) * (S.card : ℝ) ^ 2 := by
          have hmul : (S.card : ℝ) * ((S.card : ℝ) - 1) ≤ (S.card : ℝ) ^ 2 := by nlinarith
          exact le_trans hcap (mul_le_mul_of_nonneg_left hmul (by positivity))
        have hrew : ((m : ℝ) / (S.card : ℝ)) ^ (1 / E) * (S.card : ℝ) ^ 2 =
            (m : ℝ) ^ (1 / E) * (S.card : ℝ) ^ (2 - 1 / E) := by
          rw [Real.div_rpow hm_pos.le hSpos.le, div_mul_eq_mul_div,
              show (S.card : ℝ) ^ 2 = (S.card : ℝ) ^ (2 : ℝ) by norm_cast,
              mul_div_assoc, ← Real.rpow_sub hSpos]
        rw [mul_assoc] at h1 ⊢; rw [hrew] at h1; exact h1
      · have hS_eq1 : S.card = 1 := by omega
        rcases Finset.card_eq_one.mp hS_eq1 with ⟨u, rfl⟩
        have h0 : (doubleEdgeCount G' {u} : ℝ) = 0 := by
          rw [doubleEdgeCount_cast_eq_sum_adjMat]; simp [adjMat]
        rw [h0]; positivity
    by_cases hℓ2k : ℓ ≤ 2 * k
    · have h1 : ∑ i ∈ P k, ∑ j ∈ P ℓ, adjMat G' i j ≤ (doubleEdgeCount G' (P ℓ) : ℝ) := by
        rw [doubleEdgeCount_cast_eq_sum_adjMat]
        exact Finset.sum_le_sum_of_subset_of_nonneg hP_sub
          (fun _ _ _ => Finset.sum_nonneg (fun _ _ => adjMat_nonneg G' _ _))
      have h2 := hde_le (P ℓ) (by rw [hP_card ℓ hℓm]; omega)
      rw [hP_card ℓ hℓm] at h2
      have hsplit : (ℓ : ℝ) ^ (2 - 1 / E) = (ℓ : ℝ) ^ (1 - 1 / E) * (ℓ : ℝ) := by
        rw [← Real.rpow_add_one hℓ_pos.ne']; congr 1; ring
      have hℓ_rpow : (ℓ : ℝ) ^ (1 - 1 / E) ≤ 2 * (k : ℝ) ^ (1 - 1 / E) := by
        have h1E_pos : 0 < 1 - 1 / E := by rw [sub_pos, div_lt_one hE_pos]; linarith
        have hle2 : (2 : ℝ) ^ (1 - 1 / E) ≤ 2 := by
          calc (2 : ℝ) ^ (1 - 1 / E) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [div_pos one_pos hE_pos])
            _ = 2 := Real.rpow_one 2
        calc (ℓ : ℝ) ^ (1 - 1 / E)
            ≤ (2 * (k : ℝ)) ^ (1 - 1 / E) := Real.rpow_le_rpow hℓ_pos.le (by exact_mod_cast hℓ2k) h1E_pos.le
          _ = (2 : ℝ) ^ (1 - 1 / E) * (k : ℝ) ^ (1 - 1 / E) := Real.mul_rpow (by norm_num) hk_pos.le
          _ ≤ 2 * (k : ℝ) ^ (1 - 1 / E) := mul_le_mul_of_nonneg_right hle2 (Real.rpow_nonneg hk_pos.le _)
      have h3 : p' * (m : ℝ) ^ (1 / E) * (ℓ : ℝ) ^ (2 - 1 / E) ≤
          2 * p' * (m : ℝ) ^ (1 / E) * (k : ℝ) ^ (1 - 1 / E) * (ℓ : ℝ) := by
        rw [hsplit]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hℓ_rpow (by positivity : 0 ≤ p' * (m : ℝ) ^ (1 / E))) hℓ_pos.le
        linarith
      linarith
    · push Not at hℓ2k
      set T : Finset (Fin m) := P ℓ \ P k
      have hT_card : T.card = ℓ - k := by
        dsimp [T]; rw [Finset.card_sdiff_of_subset hP_sub, hP_card ℓ hℓm, hP_card k (le_trans hkℓ hℓm)]
      have hkT : k ≤ T.card := by omega
      have hT_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast (by omega : 0 < T.card)
      rcases powersetCard_exists_ge_avg G' (P k) T hk1 hkT with ⟨B', hB'mem, hB'avg⟩
      rcases Finset.mem_powersetCard.mp hB'mem with ⟨hB'sub, hB'card⟩
      have hdisj : Disjoint (P k) B' :=
        Disjoint.mono_right hB'sub Finset.disjoint_sdiff
      have hU_card : (P k ∪ B').card = 2 * k := by
        rw [Finset.card_union_of_disjoint hdisj, hP_card k (le_trans hkℓ hℓm), hB'card]; omega
      -- 2 * ∑_{P k, B'} ≤ doubleEdgeCount (P k ∪ B')
      have hcross_le : 2 * ∑ i ∈ P k, ∑ j ∈ B', adjMat G' i j ≤
          (doubleEdgeCount G' (P k ∪ B') : ℝ) := by
        rw [doubleEdgeCount_cast_eq_sum_adjMat, Finset.sum_union hdisj]
        simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
        have hsym : ∑ i ∈ B', ∑ j ∈ P k, adjMat G' i j = ∑ i ∈ P k, ∑ j ∈ B', adjMat G' i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => adjMat_symm G' j i))
        have hnn1 : 0 ≤ ∑ i ∈ P k, ∑ j ∈ P k, adjMat G' i j :=
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => adjMat_nonneg G' _ _))
        have hnn2 : 0 ≤ ∑ i ∈ B', ∑ j ∈ B', adjMat G' i j :=
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => adjMat_nonneg G' _ _))
        linarith
      have hcapU := hde_le (P k ∪ B') (by omega)
      rw [hU_card] at hcapU
      have h2k_rpow : ((2 * k : ℕ) : ℝ) ^ (2 - 1 / E) ≤ 4 * (k : ℝ) ^ (2 - 1 / E) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hk_pos.le]
        have h2le4 : (2 : ℝ) ^ (2 - 1 / E) ≤ 4 := by
          calc (2 : ℝ) ^ (2 - 1 / E) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [div_pos one_pos hE_pos])
            _ = 4 := by norm_num
        exact mul_le_mul_of_nonneg_right h2le4 (Real.rpow_nonneg hk_pos.le _)
      have hB'ub : ∑ i ∈ P k, ∑ j ∈ B', adjMat G' i j ≤
          2 * p' * (m : ℝ) ^ (1 / E) * (k : ℝ) ^ (2 - 1 / E) := by
        have h1 : p' * (m : ℝ) ^ (1 / E) * ((2 * k : ℕ) : ℝ) ^ (2 - 1 / E) ≤
            4 * p' * (m : ℝ) ^ (1 / E) * (k : ℝ) ^ (2 - 1 / E) := by
          have := mul_le_mul_of_nonneg_left h2k_rpow (by positivity : 0 ≤ p' * (m : ℝ) ^ (1 / E))
          linarith
        linarith
      have hT_ub : ∑ i ∈ P k, ∑ j ∈ T, adjMat G' i j ≤
          2 * p' * (m : ℝ) ^ (1 / E) * (k : ℝ) ^ (1 - 1 / E) * ((ℓ : ℝ) - (k : ℝ)) := by
        have h1 : (k : ℝ) / (T.card : ℝ) * (∑ i ∈ P k, ∑ j ∈ T, adjMat G' i j) ≤
            2 * p' * (m : ℝ) ^ (1 / E) * (k : ℝ) ^ (2 - 1 / E) := le_trans hB'avg hB'ub
        have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hT_pos.le hk_pos.le)
        have hlhs : ((T.card : ℝ) / (k : ℝ)) * (((k : ℝ) / (T.card : ℝ)) * ∑ i ∈ P k, ∑ j ∈ T, adjMat G' i j) =
            ∑ i ∈ P k, ∑ j ∈ T, adjMat G' i j := by field_simp [hk_pos.ne', hT_pos.ne']
        have hsplitk : (k : ℝ) ^ (2 - 1 / E) = (k : ℝ) ^ (1 - 1 / E) * (k : ℝ) := by
          rw [← Real.rpow_add_one hk_pos.ne']; congr 1; ring
        have hTcast : (T.card : ℝ) = (ℓ : ℝ) - (k : ℝ) := by rw [hT_card, Nat.cast_sub hkℓ]
        have hrhs : ((T.card : ℝ) / (k : ℝ)) * (2 * p' * (m : ℝ) ^ (1 / E) * (k : ℝ) ^ (2 - 1 / E)) =
            2 * p' * (m : ℝ) ^ (1 / E) * (k : ℝ) ^ (1 - 1 / E) * ((ℓ : ℝ) - (k : ℝ)) := by
          rw [hsplitk, hTcast]; field_simp [hk_pos.ne']
        linarith
      have hPk_ub : ∑ i ∈ P k, ∑ j ∈ P k, adjMat G' i j ≤
          p' * (m : ℝ) ^ (1 / E) * (k : ℝ) ^ (1 - 1 / E) * (k : ℝ) := by
        rw [← doubleEdgeCount_cast_eq_sum_adjMat]
        have h1 := hde_le (P k) (by rw [hP_card k (le_trans hkℓ hℓm)]; omega)
        rw [hP_card k (le_trans hkℓ hℓm)] at h1
        have hsplitk : (k : ℝ) ^ (2 - 1 / E) = (k : ℝ) ^ (1 - 1 / E) * (k : ℝ) := by
          rw [← Real.rpow_add_one hk_pos.ne']; congr 1; ring
        rw [hsplitk] at h1; linarith
      have hsplit_Pl : ∑ i ∈ P k, ∑ j ∈ P ℓ, adjMat G' i j =
          (∑ i ∈ P k, ∑ j ∈ P k, adjMat G' i j) + ∑ i ∈ P k, ∑ j ∈ T, adjMat G' i j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hP_sub]
      rw [hsplit_Pl]
      have hpos_fac : 0 ≤ p' * (m : ℝ) ^ (1 / E) * (k : ℝ) ^ (1 - 1 / E) * (k : ℝ) := by positivity
      linarith
  -- Step 3: Abel decomposition v_i = ∑_{k ≥ i} c_k, c_k ≥ 0
  let c : Fin m → ℝ := fun k =>
    v k - if h : k.val + 1 < m then v ⟨k.val + 1, h⟩ else 0
  have hc_nonneg : ∀ k : Fin m, 0 ≤ c k := by
    intro k; dsimp [c]; split_ifs with h
    · have hle : k ≤ ⟨k.val + 1, h⟩ := by simp [Fin.le_iff_val_le_val]
      linarith [hv_anti k ⟨k.val + 1, h⟩ hle]
    · linarith [hv_nonneg k]
  have hv_abel : ∀ i : Fin m, v i = ∑ k : Fin m, if i.val ≤ k.val then c k else 0 := by
    intro i
    -- Prove by reverse induction on m - i.val
    suffices ∀ d : ℕ, ∀ j : Fin m, m - j.val = d →
        v j = ∑ k : Fin m, if j.val ≤ k.val then c k else 0 by
      exact this (m - i.val) i rfl
    intro d
    induction d with
    | zero => intro j hj; omega
    | succ d ih =>
      intro j hj
      by_cases hlast : j.val + 1 < m
      · set j1 : Fin m := ⟨j.val + 1, hlast⟩
        have hsplit : (∑ k : Fin m, if j.val ≤ k.val then c k else 0) =
            c j + ∑ k : Fin m, if j1.val ≤ k.val then c k else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [le_refl, ↓reduceIte]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hnot : ¬ j1.val ≤ j.val := by dsimp [j1]; omega
          simp only [hnot, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hne : k.val ≠ j.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          by_cases hjk : j.val ≤ k.val
          · have hj1k : j1.val ≤ k.val := by dsimp [j1]; omega
            simp [hjk, hj1k]
          · have hj1k : ¬ j1.val ≤ k.val := by dsimp [j1]; omega
            simp [hjk, hj1k]
        rw [hsplit, ← ih j1 (by dsimp [j1]; omega)]
        dsimp [c, j1]; rw [dif_pos hlast]; ring
      · have hsplit : (∑ k : Fin m, if j.val ≤ k.val then c k else 0) = c j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [le_refl, ↓reduceIte]
          have h0 : ∑ k ∈ Finset.univ.erase j, (if j.val ≤ k.val then c k else 0) = 0 := by
            refine Finset.sum_eq_zero (fun k hk => ?_)
            have hne : k.val ≠ j.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
            have hnot : ¬ j.val ≤ k.val := by omega
            simp [hnot]
          linarith
        rw [hsplit]; dsimp [c]; rw [dif_neg hlast]; ring
  -- Expand quadratic form in c_k c_ℓ and bound each pair by 2 * (prefix-pair bound)
  have hq_abel : ∑ i : Fin m, ∑ j : Fin m, v i * adjMat G' (σ i) (σ j) * v j ≤
      4 * p' * (m : ℝ) ^ (1 / E) *
        (∑ k : Fin m, c k * ((k.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E)) *
        (∑ ℓ : Fin m, c ℓ * ((ℓ.val + 1 : ℕ) : ℝ)) := by
    have hexpand : ∑ i : Fin m, ∑ j : Fin m, v i * adjMat G' (σ i) (σ j) * v j =
        ∑ k : Fin m, ∑ ℓ : Fin m,
          c k * c ℓ * (∑ i ∈ P (k.val + 1), ∑ j ∈ P (ℓ.val + 1), adjMat G' i j) := by
      have hterm : ∀ i j : Fin m, v i * adjMat G' (σ i) (σ j) * v j =
          ∑ k : Fin m, ∑ ℓ : Fin m,
            if i.val ≤ k.val ∧ j.val ≤ ℓ.val then c k * c ℓ * adjMat G' (σ i) (σ j) else 0 := by
        intro i j
        conv_lhs => rw [hv_abel i, hv_abel j]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ℓ _ => ?_)
        split_ifs with h1 h2 h3 <;> ring_nf <;> simp_all
      simp_rw [hterm]
      calc ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ ℓ : Fin m,
              (if i.val ≤ k.val ∧ j.val ≤ ℓ.val then c k * c ℓ * adjMat G' (σ i) (σ j) else 0)
          = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, ∑ ℓ : Fin m,
              (if i.val ≤ k.val ∧ j.val ≤ ℓ.val then c k * c ℓ * adjMat G' (σ i) (σ j) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ ℓ : Fin m,
              (if i.val ≤ k.val ∧ j.val ≤ ℓ.val then c k * c ℓ * adjMat G' (σ i) (σ j) else 0) :=
            Finset.sum_comm
        _ = ∑ k : Fin m, ∑ ℓ : Fin m, ∑ i : Fin m, ∑ j : Fin m,
              (if i.val ≤ k.val ∧ j.val ≤ ℓ.val then c k * c ℓ * adjMat G' (σ i) (σ j) else 0) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            calc ∑ i : Fin m, ∑ j : Fin m, ∑ ℓ : Fin m, _
                = ∑ i : Fin m, ∑ ℓ : Fin m, ∑ j : Fin m, _ :=
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
              _ = ∑ ℓ : Fin m, ∑ i : Fin m, ∑ j : Fin m, _ := Finset.sum_comm
        _ = ∑ k : Fin m, ∑ ℓ : Fin m,
              c k * c ℓ * (∑ i ∈ P (k.val + 1), ∑ j ∈ P (ℓ.val + 1), adjMat G' i j) := by
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun ℓ _ => ?_))
            have hP_sum : ∀ f : Fin m → ℝ, ∀ t : Fin m,
                (∑ a : Fin m, if a.val ≤ t.val then f (σ a) else 0) = ∑ x ∈ P (t.val + 1), f x := by
              intro f t
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun a _ => σ a) ?_ ?_ ?_ ?_
              · intro a ha
                have hlt : a.val < t.val + 1 := Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hlt⟩
              · intro a₁ _ a₂ _ h; exact σ.injective h
              · intro x hx
                have hle : (σ.symm x).val ≤ t.val := Nat.lt_succ_iff.mp (Finset.mem_filter.mp hx).2
                exact ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, by simp⟩
              · intro _ _; rfl
            calc ∑ i : Fin m, ∑ j : Fin m,
                    (if i.val ≤ k.val ∧ j.val ≤ ℓ.val then c k * c ℓ * adjMat G' (σ i) (σ j) else 0)
                = ∑ i : Fin m, if i.val ≤ k.val then
                    ∑ j : Fin m, if j.val ≤ ℓ.val then c k * c ℓ * adjMat G' (σ i) (σ j) else 0 else 0 := by
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  by_cases hik : i.val ≤ k.val
                  · simp [hik]
                  · simp [hik]
              _ = ∑ i ∈ P (k.val + 1), ∑ j ∈ P (ℓ.val + 1), c k * c ℓ * adjMat G' i j := by
                  have h1 := hP_sum (fun x => ∑ j ∈ P (ℓ.val + 1), c k * c ℓ * adjMat G' x j) k
                  rw [← h1]
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  split_ifs with hik
                  · exact hP_sum (fun y => c k * c ℓ * adjMat G' (σ i) y) ℓ
                  · rfl
              _ = c k * c ℓ * (∑ i ∈ P (k.val + 1), ∑ j ∈ P (ℓ.val + 1), adjMat G' i j) := by
                  simp_rw [← Finset.mul_sum]
    rw [hexpand]
    -- Bound every (k, ℓ) pair by 2 p' m^(1/E) * (k^{1-1/E} ℓ + ℓ^{1-1/E} k)
    have hpair : ∀ k ℓ : Fin m,
        ∑ i ∈ P (k.val + 1), ∑ j ∈ P (ℓ.val + 1), adjMat G' i j ≤
          2 * p' * (m : ℝ) ^ (1 / E) *
            (((k.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) * ((ℓ.val + 1 : ℕ) : ℝ) +
             ((ℓ.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) * ((k.val + 1 : ℕ) : ℝ)) := by
      intro k ℓ
      by_cases hkl : k.val ≤ ℓ.val
      · have h1 := hprefix (k.val + 1) (ℓ.val + 1) (by omega) (by omega) (by omega)
        have hnn : 0 ≤ 2 * p' * (m : ℝ) ^ (1 / E) *
            (((ℓ.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) * ((k.val + 1 : ℕ) : ℝ)) := by positivity
        linarith
      · have hlk : ℓ.val ≤ k.val := by omega
        have hsym : ∑ i ∈ P (k.val + 1), ∑ j ∈ P (ℓ.val + 1), adjMat G' i j =
            ∑ i ∈ P (ℓ.val + 1), ∑ j ∈ P (k.val + 1), adjMat G' i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => adjMat_symm G' j i))
        rw [hsym]
        have h1 := hprefix (ℓ.val + 1) (k.val + 1) (by omega) (by omega) (by omega)
        have hnn : 0 ≤ 2 * p' * (m : ℝ) ^ (1 / E) *
            (((k.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) * ((ℓ.val + 1 : ℕ) : ℝ)) := by positivity
        linarith
    have hsum_le : ∑ k : Fin m, ∑ ℓ : Fin m,
        c k * c ℓ * (∑ i ∈ P (k.val + 1), ∑ j ∈ P (ℓ.val + 1), adjMat G' i j) ≤
        ∑ k : Fin m, ∑ ℓ : Fin m,
          c k * c ℓ * (2 * p' * (m : ℝ) ^ (1 / E) *
            (((k.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) * ((ℓ.val + 1 : ℕ) : ℝ) +
             ((ℓ.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) * ((k.val + 1 : ℕ) : ℝ))) :=
      Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun ℓ _ =>
        mul_le_mul_of_nonneg_left (hpair k ℓ) (mul_nonneg (hc_nonneg k) (hc_nonneg ℓ))))
    have hrhs_eq : ∑ k : Fin m, ∑ ℓ : Fin m,
        c k * c ℓ * (2 * p' * (m : ℝ) ^ (1 / E) *
          (((k.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) * ((ℓ.val + 1 : ℕ) : ℝ) +
           ((ℓ.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) * ((k.val + 1 : ℕ) : ℝ))) =
        4 * p' * (m : ℝ) ^ (1 / E) *
          (∑ k : Fin m, c k * ((k.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E)) *
          (∑ ℓ : Fin m, c ℓ * ((ℓ.val + 1 : ℕ) : ℝ)) := by
      have hterm : ∀ k ℓ : Fin m,
          c k * c ℓ * (2 * p' * (m : ℝ) ^ (1 / E) *
            (((k.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) * ((ℓ.val + 1 : ℕ) : ℝ) +
             ((ℓ.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) * ((k.val + 1 : ℕ) : ℝ))) =
          (2 * p' * (m : ℝ) ^ (1 / E)) *
            ((c k * ((k.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E)) * (c ℓ * ((ℓ.val + 1 : ℕ) : ℝ))) +
          (2 * p' * (m : ℝ) ^ (1 / E)) *
            ((c k * ((k.val + 1 : ℕ) : ℝ)) * (c ℓ * ((ℓ.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E))) :=
        fun _ _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  -- Step 4: Summation by parts + Cauchy–Schwarz on both sums
  have hsum_by_parts : ∀ w : ℕ → ℝ, w 0 = 0 →
      (∑ k : Fin m, c k * w (k.val + 1)) =
        ∑ i : Fin m, v i * (w (i.val + 1) - w i.val) := by
    intro w hw0
    have hwtel : ∀ k : Fin m, w (k.val + 1) =
        ∑ i : Fin m, if i.val ≤ k.val then w (i.val + 1) - w i.val else 0 := by
      intro k
      have h1 := Finset.sum_range_sub w (k.val + 1)
      rw [hw0, sub_zero] at h1
      rw [← h1, ← Finset.sum_filter]
      refine Finset.sum_bij (fun a ha => ⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) (by omega)⟩) ?_ ?_ ?_ ?_
      · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)⟩
      · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
      · intro i hi; exact ⟨i.val, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2), rfl⟩
      · intro _ _; rfl
    calc ∑ k : Fin m, c k * w (k.val + 1)
        = ∑ k : Fin m, ∑ i : Fin m, if i.val ≤ k.val then c k * (w (i.val + 1) - w i.val) else 0 := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [hwtel k, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> ring)
      _ = ∑ i : Fin m, ∑ k : Fin m, if i.val ≤ k.val then c k * (w (i.val + 1) - w i.val) else 0 :=
          Finset.sum_comm
      _ = ∑ i : Fin m, v i * (w (i.val + 1) - w i.val) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hv_abel i, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
  have hsum1 : ∑ ℓ : Fin m, c ℓ * ((ℓ.val + 1 : ℕ) : ℝ) ≤
      Real.sqrt (m : ℝ) * Real.sqrt (∑ i : Fin m, (v i) ^ 2) := by
    have hsbp := hsum_by_parts (fun t => (t : ℝ)) (by simp)
    have hdiff : ∀ i : Fin m, ((i.val + 1 : ℕ) : ℝ) - (i.val : ℝ) = 1 := fun i => by push_cast; ring
    simp_rw [hdiff, mul_one] at hsbp
    rw [hsbp]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun _ => (1 : ℝ)) v
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hnonneg : 0 ≤ ∑ i : Fin m, v i := Finset.sum_nonneg (fun i _ => hv_nonneg i)
    rw [← Real.sqrt_mul hm_pos.le]
    exact Real.le_sqrt_of_sq_le hcs
  have hsum2 : ∑ k : Fin m, c k * ((k.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) ≤
      Real.sqrt ((m : ℝ) ^ (1 - 2 / E) / (1 - 2 / E)) * Real.sqrt (∑ i : Fin m, (v i) ^ 2) := by
    have h1E_pos : 0 < 1 - 1 / E := by rw [sub_pos, div_lt_one hE_pos]; linarith
    have hsbp := hsum_by_parts (fun t => (t : ℝ) ^ (1 - 1 / E)) (by rw [Nat.cast_zero, Real.zero_rpow h1E_pos.ne'])
    rw [hsbp]
    have hdiff_le : ∀ i : Fin m,
        ((i.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) - (i.val : ℝ) ^ (1 - 1 / E) ≤
          ((i.val + 1 : ℕ) : ℝ) ^ (-(1 / E)) := by
      intro i
      cases hval : i.val with
      | zero =>
        simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow,
          Real.zero_rpow h1E_pos.ne', sub_zero, le_refl]
      | succ t =>
        set n : ℝ := ((t + 2 : ℕ) : ℝ)
        have hn_pos : 0 < n := by dsimp [n]; positivity
        have h1n_pos : 0 < 1 - 1 / n := by
          have : (1 : ℝ) < n := by dsimp [n]; norm_cast; omega
          rw [sub_pos, div_lt_one hn_pos]; exact this
        have h1n_nonneg : 0 ≤ 1 - 1 / n := h1n_pos.le
        have h1n_le1 : 1 - 1 / n ≤ 1 := by linarith [div_pos one_pos hn_pos]
        have hrpow_ge : 1 - 1 / n ≤ (1 - 1 / n) ^ (1 - 1 / E) := by
          calc 1 - 1 / n = (1 - 1 / n) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (1 - 1 / n) ^ (1 - 1 / E) :=
              Real.rpow_le_rpow_of_exponent_ge h1n_pos h1n_le1 (by linarith [div_pos one_pos hE_pos])
        have hmul := mul_le_mul_of_nonneg_left hrpow_ge (Real.rpow_pos_of_pos hn_pos (1 - 1 / E)).le
        have hrhs : n ^ (1 - 1 / E) * (1 - 1 / n) ^ (1 - 1 / E) = ((t + 1 : ℕ) : ℝ) ^ (1 - 1 / E) := by
          rw [← Real.mul_rpow hn_pos.le h1n_nonneg]
          congr 1; dsimp [n]; field_simp [hn_pos.ne']; push_cast; ring
        have hlhs : n ^ (1 - 1 / E) * (1 - 1 / n) = n ^ (1 - 1 / E) - n ^ (-(1 / E)) := by
          have hsplit : n ^ (1 - 1 / E) = n ^ (-(1 / E)) * n := by
            rw [← Real.rpow_add_one hn_pos.ne']; congr 1; ring
          have hdiv : n ^ (1 - 1 / E) / n = n ^ (-(1 / E)) := by
            rw [hsplit, mul_div_cancel_right₀ _ hn_pos.ne']
          calc n ^ (1 - 1 / E) * (1 - 1 / n) = n ^ (1 - 1 / E) - n ^ (1 - 1 / E) / n := by ring
            _ = n ^ (1 - 1 / E) - n ^ (-(1 / E)) := by rw [hdiv]
        rw [hlhs, hrhs] at hmul
        change n ^ (1 - 1 / E) - ((t + 1 : ℕ) : ℝ) ^ (1 - 1 / E) ≤ n ^ (-(1 / E))
        linarith
    have hle1 : ∑ i : Fin m, v i * (((i.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E) - (i.val : ℝ) ^ (1 - 1 / E)) ≤
        ∑ i : Fin m, v i * ((i.val + 1 : ℕ) : ℝ) ^ (-(1 / E)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdiff_le i) (hv_nonneg i))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun i : Fin m => ((i.val + 1 : ℕ) : ℝ) ^ (-(1 / E))) v
    have hsum_pow : ∑ i : Fin m, (((i.val + 1 : ℕ) : ℝ) ^ (-(1 / E))) ^ 2 ≤
        (m : ℝ) ^ (1 - 2 / E) / (1 - 2 / E) := by
      have hsq : ∀ i : Fin m, (((i.val + 1 : ℕ) : ℝ) ^ (-(1 / E))) ^ 2 =
          ((i.val + 1 : ℕ) : ℝ) ^ ((1 - 2 / E) - 1) := by
        intro i
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
      simp_rw [hsq]
      have hfin : ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) ^ ((1 - 2 / E) - 1) =
          ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ ((1 - 2 / E) - 1) := by
        refine Finset.sum_bij (fun i _ => i.val) (fun i _ => Finset.mem_range.mpr i.isLt)
          (fun _ _ _ _ h => Fin.ext h)
          (fun b hb => ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hfin]
      exact sum_rpow_sub_one_le h12E_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hE_pos]) m
    have hcs2 : (∑ i : Fin m, v i * ((i.val + 1 : ℕ) : ℝ) ^ (-(1 / E))) ^ 2 ≤
        ((m : ℝ) ^ (1 - 2 / E) / (1 - 2 / E)) * ∑ i : Fin m, (v i) ^ 2 := by
      have hcomm : ∑ i : Fin m, v i * ((i.val + 1 : ℕ) : ℝ) ^ (-(1 / E)) =
          ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) ^ (-(1 / E)) * v i :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      rw [hcomm]
      exact le_trans hcs (mul_le_mul_of_nonneg_right hsum_pow (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    have hle2 : ∑ i : Fin m, v i * ((i.val + 1 : ℕ) : ℝ) ^ (-(1 / E)) ≤
        Real.sqrt ((m : ℝ) ^ (1 - 2 / E) / (1 - 2 / E)) * Real.sqrt (∑ i : Fin m, (v i) ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hcs2
    exact le_trans hle1 hle2
  -- Step 5: Multiply and cancel m^{1/E} identically!
  have hprod_le : (∑ k : Fin m, c k * ((k.val + 1 : ℕ) : ℝ) ^ (1 - 1 / E)) *
      (∑ ℓ : Fin m, c ℓ * ((ℓ.val + 1 : ℕ) : ℝ)) ≤
      ((m : ℝ) ^ (1 - 1 / E) / Real.sqrt (1 - 2 / E)) * ∑ i : Fin m, (v i) ^ 2 := by
    have h1 := mul_le_mul hsum2 hsum1
      (Finset.sum_nonneg (fun ℓ _ => mul_nonneg (hc_nonneg ℓ) (by positivity)))
      (by positivity)
    have hrew : (Real.sqrt ((m : ℝ) ^ (1 - 2 / E) / (1 - 2 / E)) * Real.sqrt (∑ i : Fin m, (v i) ^ 2)) *
        (Real.sqrt (m : ℝ) * Real.sqrt (∑ i : Fin m, (v i) ^ 2)) =
        ((m : ℝ) ^ (1 - 1 / E) / Real.sqrt (1 - 2 / E)) * ∑ i : Fin m, (v i) ^ 2 := by
      rw [Real.sqrt_div (Real.rpow_nonneg hm_pos.le _)]
      have hsqv : Real.sqrt (∑ i : Fin m, (v i) ^ 2) * Real.sqrt (∑ i : Fin m, (v i) ^ 2) =
          ∑ i : Fin m, (v i) ^ 2 := Real.mul_self_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hsqm : Real.sqrt ((m : ℝ) ^ (1 - 2 / E)) * Real.sqrt (m : ℝ) = (m : ℝ) ^ (1 - 1 / E) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le,
            ← Real.rpow_add hm_pos]; congr 1; ring
      calc (Real.sqrt ((m : ℝ) ^ (1 - 2 / E)) / Real.sqrt (1 - 2 / E) * Real.sqrt (∑ i, (v i) ^ 2)) *
            (Real.sqrt (m : ℝ) * Real.sqrt (∑ i, (v i) ^ 2))
          = (Real.sqrt ((m : ℝ) ^ (1 - 2 / E)) * Real.sqrt (m : ℝ) / Real.sqrt (1 - 2 / E)) *
            (Real.sqrt (∑ i, (v i) ^ 2) * Real.sqrt (∑ i, (v i) ^ 2)) := by ring
        _ = ((m : ℝ) ^ (1 - 1 / E) / Real.sqrt (1 - 2 / E)) * ∑ i : Fin m, (v i) ^ 2 := by
            rw [hsqm, hsqv]
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hprod_le (by positivity : 0 ≤ 4 * p' * (m : ℝ) ^ (1 / E))
  have hcancel : 4 * p' * (m : ℝ) ^ (1 / E) *
      (((m : ℝ) ^ (1 - 1 / E) / Real.sqrt (1 - 2 / E)) * ∑ i : Fin m, (v i) ^ 2) =
      (4 / Real.sqrt (1 - 2 / E)) * (m : ℝ) * p' * ∑ i : Fin m, (x i) ^ 2 := by
    rw [hv_norm]
    have hm1 : (m : ℝ) ^ (1 / E) * (m : ℝ) ^ (1 - 1 / E) = (m : ℝ) := by
      rw [← Real.rpow_add hm_pos, show 1 / E + (1 - 1 / E) = 1 by ring, Real.rpow_one]
    calc 4 * p' * (m : ℝ) ^ (1 / E) * (((m : ℝ) ^ (1 - 1 / E) / Real.sqrt (1 - 2 / E)) * ∑ i, (x i) ^ 2)
        = (4 / Real.sqrt (1 - 2 / E)) * ((m : ℝ) ^ (1 / E) * (m : ℝ) ^ (1 - 1 / E)) * p' * ∑ i, (x i) ^ 2 := by ring
      _ = (4 / Real.sqrt (1 - 2 / E)) * (m : ℝ) * p' * ∑ i, (x i) ^ 2 := by rw [hm1]
  linarith

/-- Specialization of `Lemma G2.1` at `E_1 = 20`: `xᵀ A x ≤ 4.25 m p' ‖x‖₂²`. -/
lemma lemma_g2_1_E20 {m : ℕ} (hm : 2 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ 20)
    (x : Fin m → ℝ) :
    quadForm (adjMat G') x ≤ 4.25 * (m : ℝ) * combDensity G' Finset.univ * ∑ i : Fin m, (x i) ^ 2 := by
  have hraw := lemma_g2_1_spectral_radius hm G' (by norm_num : (2 : ℝ) < 20) hp'_pos hac x
  have hcoef : 4 / Real.sqrt (1 - 2 / (20 : ℝ)) ≤ 4.25 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (4 / 4.25 : ℝ) ≤ Real.sqrt (1 - 2 / (20 : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hfac : 0 ≤ (m : ℝ) * combDensity G' Finset.univ * ∑ i : Fin m, (x i) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) hp'_pos.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_right hcoef hfac
  linarith

/-- Helper: Bernoulli cap + plain `B-W2` density preservation on `|V'| > (5/6) m` for `m ≥ 500`, `E = 20`. -/
lemma g2_2_truncation_density {m : ℕ} (hm : 500 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ 20)
    (V' : Finset (Fin m)) (hV' : (5 / 6 : ℝ) * (m : ℝ) < (V'.card : ℝ)) :
    (1 / 2 : ℝ) * combDensity G' Finset.univ < quadDensity G' V' := by
  have hm_ge2 : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hm_r : (500 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set p' : ℝ := combDensity G' Finset.univ
  set ρ' : ℝ := quadDensity G' Finset.univ
  have hρ'_eq : ρ' = ((m : ℝ) - 1) / (m : ℝ) * p' := by
    dsimp [ρ', p']
    have h := quadDensity_eq_combDensity G' Finset.univ (by simpa using hm_ge2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [h]; field_simp [hm_r_pos.ne']
  have hρ'_def : ρ' = (∑ i : Fin m, ∑ j : Fin m, adjMat G' i j) / ((m : ℝ) ^ 2) := by
    dsimp [ρ', quadDensity]; rw [Fintype.card_fin, doubleEdgeCount_cast_eq_sum_adjMat]
  have hρ'_pos : 0 < ρ' := by rw [hρ'_eq]; exact mul_pos (div_pos (by linarith) hm_r_pos) hp'_pos
  -- Discrete cap on |S| ≥ (3/8) m with ε_0 = 0.051
  have hdisc : ∀ S : Finset (Fin m), (3 / 8 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤ (1 + 0.051) * p' * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    intro S hS
    have hraw := hasAllScaleCap_to_fixed_cap G' (by norm_num : (0 : ℝ) < 20)
      (by norm_num : (0 : ℝ) < 3 / 8) (by linarith) hac S hS
    have hpow : (1 / (3 / 8 : ℝ)) ^ (1 / (20 : ℝ)) ≤ 1 + 0.051 := by
      rw [show (1 / (3 / 8 : ℝ)) = 8 / 3 by norm_num]
      have h1 := Real.rpow_le_rpow (by norm_num) (show (8 / 3 : ℝ) ≤ (1 + 0.051 : ℝ) ^ (20 : ℕ) by norm_num)
        (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((20 : ℕ) : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hfac : 0 ≤ p' * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
      have : (2 : ℝ) ≤ (S.card : ℝ) := by linarith
      exact mul_nonneg hp'_pos.le (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_right hpow hfac
    linarith
  -- Hoeffding tail for m ≥ 500: (9/32) m^2 exp(-m/32) ≤ 0.022
  have htail : ((3 / 8 : ℝ) / (1 / 2)) ^ 2 * ((m : ℝ) ^ 2 / 2) *
      Real.exp (-2 * ((1 / 2 : ℝ) - 3 / 8) ^ 2 * (m : ℝ)) ≤ 0.022 := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / 500 by positivity)
    rw [Real.log_div hm_r_pos.ne' (by norm_num)] at hlog
    have hdiff : 2 * Real.log (m : ℝ) - (m : ℝ) / 32 ≤ 2 * Real.log 500 - 15 := by linarith
    have hexp := Real.exp_le_exp.mpr hdiff
    have hlhs : Real.exp (2 * Real.log (m : ℝ) - (m : ℝ) / 32) =
        (m : ℝ) ^ 2 * Real.exp (-(m : ℝ) / 32) := by
      rw [sub_eq_add_neg, Real.exp_add, neg_div,
          show 2 * Real.log (m : ℝ) = ((2 : ℕ) : ℝ) * Real.log (m : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hm_r_pos]
    have hrhs : Real.exp (2 * Real.log 500 - 15) = 250000 / Real.exp 15 := by
      rw [Real.exp_sub, show 2 * Real.log 500 = ((2 : ℕ) : ℝ) * Real.log 500 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
    have he15 : (3260000 : ℝ) < Real.exp 15 := by
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 : (2718 / 1000 : ℝ) ^ 15 < Real.exp 1 ^ 15 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      have h2 : (3260000 : ℝ) < (2718 / 1000 : ℝ) ^ 15 := by norm_num
      linarith
    have hq : 250000 / Real.exp 15 ≤ 0.077 := by rw [div_le_iff₀ (Real.exp_pos _)]; linarith
    have hcoeff : ((3 / 8 : ℝ) / (1 / 2)) ^ 2 * ((m : ℝ) ^ 2 / 2) *
        Real.exp (-2 * ((1 / 2 : ℝ) - 3 / 8) ^ 2 * (m : ℝ)) =
        (9 / 32 : ℝ) * ((m : ℝ) ^ 2 * Real.exp (-(m : ℝ) / 32)) := by
      have : -2 * ((1 / 2 : ℝ) - 3 / 8) ^ 2 * (m : ℝ) = -(m : ℝ) / 32 := by ring
      rw [this]; ring
    rw [hcoeff]; linarith
  have hcap := lemma3_2_bernoulli_cap_general hm_ge2 G' (by norm_num : (0 : ℝ) < 3 / 8)
    (by norm_num : (3 / 8 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 0.051) hp'_pos hdisc htail
  have hV'_pos : 0 < V'.card := by
    have : (0 : ℝ) < (V'.card : ℝ) := lt_trans (by positivity) hV'
    exact_mod_cast this
  have hV'_le : V'.card ≤ m := by have := Finset.card_le_univ V'; rwa [Fintype.card_fin] at this
  have hρ_lb : (3 / 4 : ℝ) * ρ' < quadDensity G' V' := by
    rcases hV'_le.eq_or_lt with hEq | hLt
    · have hU : V' = Finset.univ := Finset.eq_univ_of_card V' (by rwa [Fintype.card_fin])
      rw [hU]; dsimp [ρ']; linarith
    · have hcap' : HasFractionalCap (adjMat G') (1 / 2) ((1 + (0.051 + 0.022)) * ρ') := by
        dsimp [ρ']; rwa [add_assoc] at hcap
      have hη_le3 : 1 - (V'.card : ℝ) / (m : ℝ) ≤ 1 / 3 := by
        have : (5 / 6 : ℝ) < (V'.card : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_r_pos).mpr hV'
        linarith only [this]
      have hbw := lemma2_1_unconditional_closed_form hm_pos (adjMat G') (adjMat_symm G')
        (adjMat_nonneg G') 0 (1 / 2) (0.051 + 0.022) le_rfl (by norm_num) (by norm_num)
        ρ' hρ'_def hρ'_pos hcap' V' hV'_pos hη_le3
      dsimp only at hbw
      have hsh_eq : shiftedDensity (adjMat G') 0 V' = quadDensity G' V' := by
        unfold shiftedDensity quadDensity
        simp only [shiftedMat, ite_self, sub_zero]
        rw [doubleEdgeCount_cast_eq_sum_adjMat]
      rw [hsh_eq] at hbw
      set η : ℝ := 1 - (V'.card : ℝ) / (m : ℝ)
      have hη_lt : η < 1 / 6 := by
        dsimp [η]; have : (5 / 6 : ℝ) < (V'.card : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_r_pos).mpr hV'
        linarith
      have hη_pos : 0 < η := by
        dsimp [η]; have : (V'.card : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_r_pos).mpr (by exact_mod_cast hLt)
        linarith
      have h1η : (5 / 6 : ℝ) < 1 - η := by linarith
      have hr1 : η / (1 - η) < 1 / 5 := by rw [div_lt_iff₀ (by linarith)]; linarith
      have hr2 : (1 + η) / (1 - η) < 7 / 5 := by rw [div_lt_iff₀ (by linarith)]; linarith
      have hsq1 : (η / (1 - η)) ^ 2 < (1 / 5) ^ 2 :=
        pow_lt_pow_left₀ hr1 (div_nonneg hη_pos.le (by linarith)) (by norm_num)
      have hsq2 : ((1 + η) / (1 - η)) ^ 2 < (7 / 5) ^ 2 :=
        pow_lt_pow_left₀ hr2 (div_nonneg (by linarith) (by linarith)) (by norm_num)
      have hdiv_gt : (3 / 4 : ℝ) < quadDensity G' V' / ρ' := by
        simp only [zero_div, sub_zero] at hbw; nlinarith
      exact (lt_div_iff₀ hρ'_pos).mp hdiv_gt
  have h499 : (499 / 500 : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hm_r_pos]; linarith
  have h1 : (1 / 2 : ℝ) * p' < (3 / 4 : ℝ) * ρ' := by
    rw [hρ'_eq]; nlinarith
  linarith

/-- Helper (Step 5 of `Lemma G2.2`): hereditary sub-cube spectral control on every `U' ⊆ A_box ∪ B_box`. -/
lemma paired_box_hereditary_spectral_cap {m r L : ℕ} (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hL_pos : (0 : ℝ) < (L : ℝ))
    {Λ p' R_rad : ℝ} (hp'_pos : 0 < p')
    (hRsq : (R_rad / (L : ℝ)) ^ 2 = 6 * (r : ℝ) / ((m : ℝ) * (L : ℝ) ^ 2))
    (u : Fin r → Fin m → ℝ)
    (hu_quad : ∀ x : Fin m → ℝ,
      quadForm (adjMat G') x ≤
        Λ * (∑ i : Fin m, (x i) ^ 2) +
        (4.25 * (m : ℝ) * p') * ∑ j : Fin r, (∑ i : Fin m, u j i * x i) ^ 2)
    (A_box B_box : Finset (Fin m)) (hdisj : Disjoint A_box B_box)
    (midA midB : Fin r → ℝ)
    (hA_rad : ∀ i ∈ A_box, ∀ j : Fin r, |u j i - midA j| ≤ R_rad / (L : ℝ))
    (hB_rad : ∀ i ∈ B_box, ∀ j : Fin r, |u j i - midB j| ≤ R_rad / (L : ℝ))
    (U' : Finset (Fin m)) (hU'_sub : U' ⊆ A_box ∪ B_box)
    (y : Fin U'.card → ℝ)
    (hyA : ∑ k ∈ Finset.univ.filter (fun k : Fin U'.card => embedFin U' k ∈ A_box), y k = 0)
    (hyB : ∑ k ∈ Finset.univ.filter (fun k : Fin U'.card => embedFin U' k ∈ B_box), y k = 0) :
    quadForm (adjMat (inducedFinGraph G' U')) y ≤
      (Λ + (6 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) * p' * (U'.card : ℝ)) *
        ∑ k : Fin U'.card, (y k) ^ 2 := by
  classical
  let e := embedFin U'
  let yExt : Fin m → ℝ := fun i =>
    if h : ∃ k : Fin U'.card, e k = i then y (Classical.choose h) else 0
  have hyExt_eval : ∀ k : Fin U'.card, yExt (e k) = y k := by
    intro k
    have hex : ∃ k' : Fin U'.card, e k' = e k := ⟨k, rfl⟩
    simp only [yExt, dif_pos hex]
    exact congrArg y (e.injective (Classical.choose_spec hex))
  have hyExt_out : ∀ i : Fin m, i ∉ U' → yExt i = 0 := by
    intro i hi
    have hno : ¬ ∃ k : Fin U'.card, e k = i := by rintro ⟨k, rfl⟩; exact hi (embedFin_mem U' k)
    simp [yExt, hno]
  have hsum_on_U : ∀ f : Fin m → ℝ, (∑ i : Fin m, f i * yExt i) = ∑ k : Fin U'.card, f (e k) * y k := by
    intro f
    have hfilt : (∑ i : Fin m, f i * yExt i) = ∑ i ∈ U', f i * yExt i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ U')]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ U'), f i * yExt i = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hyExt_out i (Finset.mem_filter.mp hi).2, mul_zero])
      simp [h0]
    calc ∑ i : Fin m, f i * yExt i = ∑ i ∈ U', f i * yExt i := hfilt
      _ = ∑ i ∈ Finset.univ.map e, f i * yExt i :=
          congrArg (fun T => ∑ i ∈ T, f i * yExt i) (liftSubset_univ U').symm
      _ = ∑ k : Fin U'.card, f (e k) * yExt (e k) := Finset.sum_map _ _ _
      _ = ∑ k : Fin U'.card, f (e k) * y k := Finset.sum_congr rfl (fun k _ => by rw [hyExt_eval k])
  have hnorm : ∑ i : Fin m, (yExt i) ^ 2 = ∑ k : Fin U'.card, (y k) ^ 2 := by
    have h1 := hsum_on_U yExt
    have hsq1 : ∑ i : Fin m, yExt i * yExt i = ∑ i : Fin m, (yExt i) ^ 2 :=
      Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    have hsq2 : ∑ k : Fin U'.card, yExt (e k) * y k = ∑ k : Fin U'.card, (y k) ^ 2 :=
      Finset.sum_congr rfl (fun k _ => by rw [hyExt_eval k, sq])
    linarith
  have hq_eq : quadForm (adjMat (inducedFinGraph G' U')) y = quadForm (adjMat G') yExt := by
    unfold quadForm
    have hinner : ∀ i : Fin m,
        (∑ j : Fin m, yExt i * adjMat G' i j * yExt j) =
          yExt i * ∑ k : Fin U'.card, adjMat G' i (e k) * y k := by
      intro i; rw [← hsum_on_U (fun j => adjMat G' i j), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    simp_rw [hinner]
    have hcomm := hsum_on_U (fun i => ∑ k : Fin U'.card, adjMat G' i (e k) * y k)
    have hsw : ∑ i : Fin m, yExt i * (∑ k : Fin U'.card, adjMat G' i (e k) * y k) =
        ∑ i : Fin m, (∑ k : Fin U'.card, adjMat G' i (e k) * y k) * yExt i :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hsw, hcomm]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k₂ _ => ?_)
    change y k₁ * adjMat G' (e k₁) (e k₂) * y k₂ = adjMat G' (e k₁) (e k₂) * y k₂ * y k₁
    ring
  have hmode : ∀ j : Fin r,
      (∑ i : Fin m, u j i * yExt i) ^ 2 ≤
        (U'.card : ℝ) * (R_rad / (L : ℝ)) ^ 2 * ∑ k : Fin U'.card, (y k) ^ 2 := by
    intro j
    rw [hsum_on_U (u j)]
    let c_k : Fin U'.card → ℝ := fun k => if e k ∈ A_box then midA j else midB j
    have hshift : ∑ k : Fin U'.card, u j (e k) * y k =
        ∑ k : Fin U'.card, (u j (e k) - c_k k) * y k := by
      have h0 : ∑ k : Fin U'.card, c_k k * y k = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin U'.card => e k ∈ A_box)]
        have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin U'.card => e k ∈ A_box), c_k k * y k = 0 := by
          have ht : ∀ k ∈ Finset.univ.filter (fun k : Fin U'.card => e k ∈ A_box),
              c_k k * y k = midA j * y k := fun k hk => by simp [c_k, (Finset.mem_filter.mp hk).2]
          rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, hyA, mul_zero]
        have hfiltB : Finset.univ.filter (fun k : Fin U'.card => e k ∉ A_box) =
            Finset.univ.filter (fun k : Fin U'.card => e k ∈ B_box) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hmem : e k ∈ A_box ∪ B_box := hU'_sub (embedFin_mem U' k)
          rcases Finset.mem_union.mp hmem with hA | hB
          · exact ⟨fun h => absurd hA h, fun h => absurd h (Finset.disjoint_left.mp hdisj hA)⟩
          · exact ⟨fun _ => hB, fun _ => Finset.disjoint_right.mp hdisj hB⟩
        have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin U'.card => e k ∉ A_box), c_k k * y k = 0 := by
          have ht : ∀ k ∈ Finset.univ.filter (fun k : Fin U'.card => e k ∉ A_box),
              c_k k * y k = midB j * y k := fun k hk => by simp [c_k, (Finset.mem_filter.mp hk).2]
          rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, hfiltB, hyB, mul_zero]
        linarith
      have hsub : ∑ k : Fin U'.card, (u j (e k) - c_k k) * y k =
          (∑ k : Fin U'.card, u j (e k) * y k) - ∑ k : Fin U'.card, c_k k * y k := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    rw [hshift]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin U'.card))
      (fun k => u j (e k) - c_k k) y
    have hrad : ∑ k : Fin U'.card, (u j (e k) - c_k k) ^ 2 ≤
        (U'.card : ℝ) * (R_rad / (L : ℝ)) ^ 2 := by
      calc ∑ k : Fin U'.card, (u j (e k) - c_k k) ^ 2
          ≤ ∑ _k : Fin U'.card, (R_rad / (L : ℝ)) ^ 2 := Finset.sum_le_sum (fun k _ => by
              have habs : |u j (e k) - c_k k| ≤ R_rad / (L : ℝ) := by
                have hmem := hU'_sub (embedFin_mem U' k)
                by_cases hA : e k ∈ A_box
                · simp only [c_k, hA, ↓reduceIte]; exact hA_rad (e k) hA j
                · simp only [c_k, hA, ↓reduceIte]
                  have hB : e k ∈ B_box := (Finset.mem_union.mp hmem).resolve_left hA
                  exact hB_rad (e k) hB j
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2)
        _ = (U'.card : ℝ) * (R_rad / (L : ℝ)) ^ 2 := by simp
    exact le_trans hcs (mul_le_mul_of_nonneg_right hrad
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hsum_modes : ∑ j : Fin r, (∑ i : Fin m, u j i * yExt i) ^ 2 ≤
      (r : ℝ) * (U'.card : ℝ) * (R_rad / (L : ℝ)) ^ 2 * ∑ k : Fin U'.card, (y k) ^ 2 := by
    calc ∑ j : Fin r, (∑ i : Fin m, u j i * yExt i) ^ 2
        ≤ ∑ _j : Fin r, ((U'.card : ℝ) * (R_rad / (L : ℝ)) ^ 2 * ∑ k : Fin U'.card, (y k) ^ 2) :=
          Finset.sum_le_sum (fun j _ => hmode j)
      _ = (r : ℝ) * (U'.card : ℝ) * (R_rad / (L : ℝ)) ^ 2 * ∑ k : Fin U'.card, (y k) ^ 2 := by
          simp [mul_assoc]
  have hq := hu_quad yExt
  rw [← hq_eq, hnorm] at hq
  have hcancel : (4.25 * (m : ℝ) * p') * ((r : ℝ) * (U'.card : ℝ) * (R_rad / (L : ℝ)) ^ 2) =
      (6 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) * p' * (U'.card : ℝ) := by
    rw [hRsq]; field_simp [hm_pos.ne', hL_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hsum_modes (by positivity : 0 ≤ 4.25 * (m : ℝ) * p')
  rw [← mul_assoc (4.25 * (m : ℝ) * p'), hcancel] at hmul
  linarith

/-- Helper (Step 4 of `Lemma G2.2`): construct disjoint rebalanced pair `(A_box, B_box)` from an ordered
dense pair `(Ba, Bb)` (`|Ba| ≤ |Bb|`, either `Ba = Bb` or `Disjoint Ba Bb`). -/
lemma paired_box_rebalance {m : ℕ} (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {p' M : ℝ} (hp'_pos : 0 < p') (hM_pos : 0 < M) (hm_pos : (0 : ℝ) < (m : ℝ))
    (Ba Bb : Finset (Fin m)) (hcase : Ba = Bb ∨ Disjoint Ba Bb)
    (hab_le : Ba.card ≤ Bb.card)
    (hBa_pos : 1 ≤ Ba.card)
    (hBa_lb : p' / (10 * M ^ 2) * (m : ℝ) < (Ba.card : ℝ))
    (hdens : (1 / 4 : ℝ) * p' * (Ba.card : ℝ) * (Bb.card : ℝ) ≤ ∑ i ∈ Ba, ∑ j ∈ Bb, adjMat G' i j) :
    ∃ A_box B_box : Finset (Fin m),
      Disjoint A_box B_box ∧
      A_box ⊆ Ba ∧ B_box ⊆ Bb ∧
      2 ≤ (A_box ∪ B_box).card ∧
      p' / (10 * M ^ 2) * (m : ℝ) ≤ ((A_box ∪ B_box).card : ℝ) ∧
      (1 / 8 : ℝ) * p' ≤ combDensity G' (A_box ∪ B_box) := by
  rcases hcase with hEq | hdisj_ab
  · subst hEq
    have hBa2 : 2 ≤ Ba.card := by
      by_contra hlt; push Not at hlt
      have h1 : Ba.card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
      have h0 : ∑ i ∈ Ba, ∑ j ∈ Ba, adjMat G' i j = 0 := by rw [hu]; simp [adjMat]
      rw [h0] at hdens
      have hpos : 0 < (1 / 4 : ℝ) * p' * (Ba.card : ℝ) * (Ba.card : ℝ) := by
        rw [h1, Nat.cast_one]; positivity
      linarith only [hdens, hpos]
    refine ⟨Ba, ∅, Finset.disjoint_empty_right _, subset_rfl, Finset.empty_subset _, ?_, ?_, ?_⟩
    · rwa [Finset.union_empty]
    · rw [Finset.union_empty]; exact hBa_lb.le
    · rw [Finset.union_empty]
      have hBa2r : (2 : ℝ) ≤ (Ba.card : ℝ) := by exact_mod_cast hBa2
      have hden : 0 < (Ba.card : ℝ) * ((Ba.card : ℝ) - 1) := by nlinarith only [hBa2r]
      unfold combDensity; rw [le_div_iff₀ hden, doubleEdgeCount_cast_eq_sum_adjMat]
      have h1 : (1 / 8 : ℝ) * p' * ((Ba.card : ℝ) * ((Ba.card : ℝ) - 1)) ≤
          (1 / 4 : ℝ) * p' * (Ba.card : ℝ) * (Ba.card : ℝ) := by
        have hba : (1 / 8 : ℝ) * ((Ba.card : ℝ) * ((Ba.card : ℝ) - 1)) ≤
            (1 / 4 : ℝ) * ((Ba.card : ℝ) * (Ba.card : ℝ)) := by nlinarith only [hBa2r]
        have hmul := mul_le_mul_of_nonneg_left hba hp'_pos.le
        have hl : p' * ((1 / 8 : ℝ) * ((Ba.card : ℝ) * ((Ba.card : ℝ) - 1))) =
            (1 / 8 : ℝ) * p' * ((Ba.card : ℝ) * ((Ba.card : ℝ) - 1)) := by ring
        have hr : p' * ((1 / 4 : ℝ) * ((Ba.card : ℝ) * (Ba.card : ℝ))) =
            (1 / 4 : ℝ) * p' * (Ba.card : ℝ) * (Ba.card : ℝ) := by ring
        linarith only [hmul, hl, hr]
      linarith only [h1, hdens]
  · rcases powersetCard_exists_ge_avg G' Ba Bb hBa_pos hab_le with ⟨Bb', hBb'mem, hBb'avg⟩
    rcases Finset.mem_powersetCard.mp hBb'mem with ⟨hBb'sub, hBb'card⟩
    have hdisj : Disjoint Ba Bb' := Disjoint.mono_right hBb'sub hdisj_ab
    have hW_card : (Ba ∪ Bb').card = 2 * Ba.card := by
      rw [Finset.card_union_of_disjoint hdisj, hBb'card]; omega
    have hcross_lb : (1 / 4 : ℝ) * p' * (Ba.card : ℝ) ^ 2 ≤
        ∑ i ∈ Ba, ∑ j ∈ Bb', adjMat G' i j := by
      have hBb_pos : (0 : ℝ) < (Bb.card : ℝ) := by
        have : 1 ≤ Bb.card := le_trans hBa_pos hab_le; positivity
      have h1 := mul_le_mul_of_nonneg_left hdens (div_nonneg (Nat.cast_nonneg Ba.card) hBb_pos.le)
      have hlhs : ((Ba.card : ℝ) / (Bb.card : ℝ)) *
          ((1 / 4 : ℝ) * p' * (Ba.card : ℝ) * (Bb.card : ℝ)) =
          (1 / 4 : ℝ) * p' * (Ba.card : ℝ) ^ 2 := by field_simp [hBb_pos.ne']
      linarith only [h1, hlhs, hBb'avg]
    refine ⟨Ba, Bb', hdisj, subset_rfl, hBb'sub, by omega, ?_, ?_⟩
    · have hcast : ((Ba ∪ Bb').card : ℝ) = 2 * (Ba.card : ℝ) := by exact_mod_cast hW_card
      have hpos : 0 < p' / (10 * M ^ 2) * (m : ℝ) := by positivity
      rw [hcast]; linarith only [hBa_lb, hpos]
    · have hW2 : (2 : ℝ) ≤ ((Ba ∪ Bb').card : ℝ) := by exact_mod_cast (by omega : 2 ≤ (Ba ∪ Bb').card)
      have hden : 0 < ((Ba ∪ Bb').card : ℝ) * (((Ba ∪ Bb').card : ℝ) - 1) := by nlinarith only [hW2]
      unfold combDensity; rw [le_div_iff₀ hden, doubleEdgeCount_cast_eq_sum_adjMat]
      have hde_ge : 2 * ∑ i ∈ Ba, ∑ j ∈ Bb', adjMat G' i j ≤
          ∑ i ∈ Ba ∪ Bb', ∑ j ∈ Ba ∪ Bb', adjMat G' i j := by
        rw [Finset.sum_union hdisj]; simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
        have hsym : ∑ i ∈ Bb', ∑ j ∈ Ba, adjMat G' i j = ∑ i ∈ Ba, ∑ j ∈ Bb', adjMat G' i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => adjMat_symm G' j i))
        have hnn1 : 0 ≤ ∑ i ∈ Ba, ∑ j ∈ Ba, adjMat G' i j :=
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => adjMat_nonneg G' _ _))
        have hnn2 : 0 ≤ ∑ i ∈ Bb', ∑ j ∈ Bb', adjMat G' i j :=
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => adjMat_nonneg G' _ _))
        linarith only [hsym, hnn1, hnn2]
      have hcast : ((Ba ∪ Bb').card : ℝ) = 2 * (Ba.card : ℝ) := by exact_mod_cast hW_card
      rw [hcast]
      have hBa_nn : (0 : ℝ) ≤ (Ba.card : ℝ) := Nat.cast_nonneg Ba.card
      nlinarith only [hcross_lb, hde_ge, hp'_pos, hBa_nn]

/-- **Lemma 3.3 (`Lemma G2.2` — Post-DI Leverage Truncation, Paired-Box Bucketing & Rebalancing):**
From `m ≥ 500`, `HasAllScaleCap G' univ 20`, `EigenvalueLe (adjMat G') r Λ` (`Λ ≥ 0, r ≥ 1`),
and `L ≥ 1`, produces disjoint subsets `A_box, B_box : Finset (Fin m)` (`W' := A_box ∪ B_box`) with:
1. `|W'| ≥ (p' / (10 * L^{2r})) * m` and `combDensity G' W' ≥ (1 / 8) * p'`;
2. Hereditary sub-cube spectral control on EVERY `U' ⊆ W'`: for every `y : Fin U'.card → ℝ`
   orthogonal to `1_{U' ∩ A_box}` AND `1_{U' ∩ B_box}`,
   `quadForm (adjMat (inducedFinGraph G' U')) y ≤ (Λ + 6 * 4.25 * r^2 / L^2 * p' * U'.card) * ‖y‖₂²`! -/
theorem lemma_g2_2_paired_box_rebalancing {m r L : ℕ} (hm : 500 ≤ m) (hr : 1 ≤ r) (hL : 1 ≤ L)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ 20)
    (hlam : EigenvalueLe (adjMat G') r Λ) :
    ∃ (A_box B_box : Finset (Fin m)),
      let W' := A_box ∪ B_box
      Disjoint A_box B_box ∧
      2 ≤ W'.card ∧
      combDensity G' Finset.univ / (10 * ((L : ℝ) ^ r) ^ 2) * (m : ℝ) ≤ (W'.card : ℝ) ∧
      (1 / 8 : ℝ) * combDensity G' Finset.univ ≤ combDensity G' W' ∧
      ∀ U' : Finset (Fin m), U' ⊆ W' →
        ∀ y : Fin U'.card → ℝ,
          (∑ k ∈ Finset.univ.filter (fun k : Fin U'.card => embedFin U' k ∈ A_box), y k) = 0 →
          (∑ k ∈ Finset.univ.filter (fun k : Fin U'.card => embedFin U' k ∈ B_box), y k) = 0 →
          quadForm (adjMat (inducedFinGraph G' U')) y ≤
            (Λ + (6 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) *
              combDensity G' Finset.univ * (U'.card : ℝ)) *
              ∑ k : Fin U'.card, (y k) ^ 2 := by
  classical
  set p' : ℝ := combDensity G' Finset.univ
  have hm_ge2 : 2 ≤ m := by omega
  have hm_r : (500 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  -- Step 1: Spectral radius ≤ 4.25 m p' → BoundedPosExcessRank
  have hspec := eigenvalueLe_to_boundedPosExcessRank (adjMat G') (adjMat_symm G') hΛ hlam
    (lemma_g2_1_E20 hm_ge2 G' hp'_pos hac)
  rcases hspec with ⟨u, hu_norm, hu_quad⟩
  -- Step 2: Leverage truncation at 6 r / m → |V'| > (5/6) m, |u_{j,i}| ≤ √(6r/m), ρ(V') > p'/2
  let lev : Fin m → ℝ := fun i => ∑ j : Fin r, (u j i) ^ 2
  let thresh : ℝ := 6 * (r : ℝ) / (m : ℝ)
  let V' : Finset (Fin m) := Finset.univ.filter (fun i => lev i ≤ thresh)
  let Slev : Finset (Fin m) := Finset.univ.filter (fun i => thresh < lev i)
  have hsum_lev : ∑ i : Fin m, lev i ≤ (r : ℝ) := by
    calc ∑ i : Fin m, lev i = ∑ j : Fin r, ∑ i : Fin m, (u j i) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _j : Fin r, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hu_norm j)
      _ = (r : ℝ) := by simp
  have hV'_gt : (5 / 6 : ℝ) * (m : ℝ) < (V'.card : ℝ) := by
    have hpart : V'.card + Slev.card = m := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
        (fun i => lev i ≤ thresh) (fun _ => (1 : ℕ))
      have hS_eq : Finset.univ.filter (fun i : Fin m => ¬ lev i ≤ thresh) = Slev := by
        ext i; simp [Slev]
      rw [hS_eq] at h; simpa [V', Slev] using h
    have hS_lt : (Slev.card : ℝ) < (m : ℝ) / 6 := by
      by_cases hSe : Slev = ∅
      · rw [hSe, Finset.card_empty, Nat.cast_zero]; positivity
      · have hSne : Slev.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
        have hlt := Finset.sum_lt_sum_of_nonempty hSne
          (fun i hi => (Finset.mem_filter.mp hi).2)
        rw [Finset.sum_const, nsmul_eq_mul] at hlt
        have hle_tot : ∑ i ∈ Slev, lev i ≤ ∑ i : Fin m, lev i :=
          Finset.sum_le_univ_sum_of_nonneg (fun i => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        have h1 : (Slev.card : ℝ) * (6 * (r : ℝ) / (m : ℝ)) < (r : ℝ) := lt_of_lt_of_le hlt (le_trans hle_tot hsum_lev)
        have h2 := mul_lt_mul_of_pos_right h1 hm_pos
        rw [mul_assoc, div_mul_cancel₀ _ hm_pos.ne'] at h2
        nlinarith
    have hcast : (V'.card : ℝ) + (Slev.card : ℝ) = (m : ℝ) := by exact_mod_cast hpart
    linarith
  have hV'_pos : (0 : ℝ) < (V'.card : ℝ) := lt_trans (by positivity) hV'_gt
  have hV'_ρ : (1 / 2 : ℝ) * p' < quadDensity G' V' :=
    g2_2_truncation_density hm G' hp'_pos hac V' hV'_gt
  set R_rad : ℝ := Real.sqrt (6 * (r : ℝ) / (m : ℝ))
  have hR_pos : 0 < R_rad := Real.sqrt_pos.mpr (by positivity)
  have hV'_u : ∀ i ∈ V', ∀ j : Fin r, |u j i| ≤ R_rad := by
    intro i hi j
    have hsq : (u j i) ^ 2 ≤ thresh :=
      le_trans (Finset.single_le_sum (f := fun j' => (u j' i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
        (Finset.mem_filter.mp hi).2
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  -- Step 3: Partition V' into M = L^r cubes and find dense pair (a, b)
  let boxMap : Fin m → (Fin r → Fin L) := fun i j => ⟨bucket1D R_rad L (u j i), bucket1D_lt hL (u j i)⟩
  let B : (Fin r → Fin L) → Finset (Fin m) := fun a => V'.filter (fun i => boxMap i = a)
  let mid : (Fin r → Fin L) → Fin r → ℝ := fun a j => midpoint1D R_rad L (a j).val
  have hB_rad : ∀ a : Fin r → Fin L, ∀ i ∈ B a, ∀ j : Fin r, |u j i - mid a j| ≤ R_rad / (L : ℝ) := by
    intro a i hi j
    rcases Finset.mem_filter.mp hi with ⟨hiV, hbox⟩
    have hval : (a j).val = bucket1D R_rad L (u j i) := (congrArg Fin.val (congrFun hbox j)).symm
    dsimp [mid]; rw [hval]; exact abs_sub_midpoint1D_le hR_pos hL (hV'_u i hiV j)
  have hB_disj : ∀ a b : Fin r → Fin L, a ≠ b → Disjoint (B a) (B b) := by
    intro a b hab; rw [Finset.disjoint_left]
    intro i hia hib
    exact hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)
  have hB_sum_card : ∑ a : Fin r → Fin L, ((B a).card : ℝ) = (V'.card : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := boxMap) (s := V')
      (t := (Finset.univ : Finset (Fin r → Fin L))) (fun _ _ => Finset.mem_univ _)
    exact_mod_cast h.symm
  have hB_sum_edges : ∑ a : Fin r → Fin L, ∑ b : Fin r → Fin L,
      (∑ i ∈ B a, ∑ j ∈ B b, adjMat G' i j) = (doubleEdgeCount G' V' : ℝ) := by
    have hinner : ∀ i ∈ V', ∑ b : Fin r → Fin L, ∑ j ∈ B b, adjMat G' i j =
        ∑ j ∈ V', adjMat G' i j := by
      intro i _
      exact (Finset.sum_fiberwise_of_maps_to (g := boxMap) (fun _ _ => Finset.mem_univ _)
        (fun j => adjMat G' i j))
    calc ∑ a : Fin r → Fin L, ∑ b : Fin r → Fin L, ∑ i ∈ B a, ∑ j ∈ B b, adjMat G' i j
        = ∑ a : Fin r → Fin L, ∑ i ∈ B a, ∑ b : Fin r → Fin L, ∑ j ∈ B b, adjMat G' i j :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ a : Fin r → Fin L, ∑ i ∈ B a, ∑ j ∈ V', adjMat G' i j :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i hi =>
            hinner i (Finset.mem_filter.mp hi).1))
      _ = ∑ i ∈ V', ∑ j ∈ V', adjMat G' i j :=
          Finset.sum_fiberwise_of_maps_to (g := boxMap) (fun _ _ => Finset.mem_univ _) _
      _ = (doubleEdgeCount G' V' : ℝ) := (doubleEdgeCount_cast_eq_sum_adjMat G' V').symm
  set M : ℝ := (L : ℝ) ^ r
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hpair_exists : ∃ a b : Fin r → Fin L,
      (1 / 4 : ℝ) * p' * ((B a).card : ℝ) * ((B b).card : ℝ) ≤ ∑ i ∈ B a, ∑ j ∈ B b, adjMat G' i j ∧
      (p' / (8 * M ^ 2)) * (V'.card : ℝ) ^ 2 ≤ ((B a).card : ℝ) * ((B b).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hterm_le : ∀ a b : Fin r → Fin L,
        ∑ i ∈ B a, ∑ j ∈ B b, adjMat G' i j ≤
          (1 / 4 : ℝ) * p' * ((B a).card : ℝ) * ((B b).card : ℝ) +
          (p' / (8 * M ^ 2)) * (V'.card : ℝ) ^ 2 := by
      intro a b
      by_cases hdens : (1 / 4 : ℝ) * p' * ((B a).card : ℝ) * ((B b).card : ℝ) ≤
          ∑ i ∈ B a, ∑ j ∈ B b, adjMat G' i j
      · have hsmall := hnone a b hdens
        have hle_prod : ∑ i ∈ B a, ∑ j ∈ B b, adjMat G' i j ≤ ((B a).card : ℝ) * ((B b).card : ℝ) := by
          calc ∑ i ∈ B a, ∑ j ∈ B b, adjMat G' i j
              ≤ ∑ _i ∈ B a, ∑ _j ∈ B b, (1 : ℝ) :=
                Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => adjMat_le_one G' i j))
            _ = ((B a).card : ℝ) * ((B b).card : ℝ) := by simp
        have hnn : 0 ≤ (1 / 4 : ℝ) * p' * ((B a).card : ℝ) * ((B b).card : ℝ) := by positivity
        linarith
      · have hnn : 0 ≤ (p' / (8 * M ^ 2)) * (V'.card : ℝ) ^ 2 := by positivity
        linarith
    have hsum_ub : (doubleEdgeCount G' V' : ℝ) ≤ (3 / 8 : ℝ) * p' * (V'.card : ℝ) ^ 2 := by
      rw [← hB_sum_edges]
      have h1 : (∑ a : Fin r → Fin L, ∑ b : Fin r → Fin L, ∑ i ∈ B a, ∑ j ∈ B b, adjMat G' i j) ≤
          ∑ a : Fin r → Fin L, ∑ b : Fin r → Fin L,
            ((1 / 4 : ℝ) * p' * ((B a).card : ℝ) * ((B b).card : ℝ) +
              (p' / (8 * M ^ 2)) * (V'.card : ℝ) ^ 2) :=
        Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hterm_le a b))
      have hcard_idx : ((Finset.univ : Finset (Fin r → Fin L)).card : ℝ) = M := by
        dsimp [M]; simp
      have hsum_rhs : ∑ a : Fin r → Fin L, ∑ b : Fin r → Fin L,
          ((1 / 4 : ℝ) * p' * ((B a).card : ℝ) * ((B b).card : ℝ) +
            (p' / (8 * M ^ 2)) * (V'.card : ℝ) ^ 2) =
          (3 / 8 : ℝ) * p' * (V'.card : ℝ) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        have hs1 : ∑ a : Fin r → Fin L, ∑ b : Fin r → Fin L,
            (1 / 4 : ℝ) * p' * ((B a).card : ℝ) * ((B b).card : ℝ) =
            (1 / 4 : ℝ) * p' * (V'.card : ℝ) ^ 2 := by
          simp_rw [← Finset.mul_sum, hB_sum_card, ← Finset.sum_mul, ← Finset.mul_sum, hB_sum_card]
          ring
        have hs2 : ∑ _a : Fin r → Fin L, ∑ _b : Fin r → Fin L,
            (p' / (8 * M ^ 2)) * (V'.card : ℝ) ^ 2 =
            (1 / 8 : ℝ) * p' * (V'.card : ℝ) ^ 2 := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, hcard_idx]
          field_simp [hM_pos.ne']
        linarith
      linarith
    have hde_gt : (1 / 2 : ℝ) * p' * (V'.card : ℝ) ^ 2 < (doubleEdgeCount G' V' : ℝ) := by
      unfold quadDensity at hV'_ρ
      exact (lt_div_iff₀ (sq_pos_of_pos hV'_pos)).mp hV'_ρ
    nlinarith [sq_pos_of_pos hV'_pos]
  rcases hpair_exists with ⟨a₀, b₀, hdens₀, hsize₀⟩
  -- Orient (a, b) so that |B a| ≤ |B b|
  have hex_ord : ∃ a b : Fin r → Fin L,
      (B a).card ≤ (B b).card ∧
      (1 / 4 : ℝ) * p' * ((B a).card : ℝ) * ((B b).card : ℝ) ≤ ∑ i ∈ B a, ∑ j ∈ B b, adjMat G' i j ∧
      (p' / (8 * M ^ 2)) * (V'.card : ℝ) ^ 2 ≤ ((B a).card : ℝ) * ((B b).card : ℝ) := by
    by_cases hle : (B a₀).card ≤ (B b₀).card
    · exact ⟨a₀, b₀, hle, hdens₀, hsize₀⟩
    · refine ⟨b₀, a₀, by omega, ?_, by linarith⟩
      have hsym : ∑ i ∈ B b₀, ∑ j ∈ B a₀, adjMat G' i j = ∑ i ∈ B a₀, ∑ j ∈ B b₀, adjMat G' i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => adjMat_symm G' j i))
      rw [hsym]; linarith
  rcases hex_ord with ⟨a, b, hab_le, hdens, hsize⟩
  have hBa_lb : p' / (10 * M ^ 2) * (m : ℝ) < ((B a).card : ℝ) := by
    have hBb_le_V : ((B b).card : ℝ) ≤ (V'.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h1 : (p' / (8 * M ^ 2)) * (V'.card : ℝ) ≤ ((B a).card : ℝ) := by
      have hmul : (p' / (8 * M ^ 2)) * (V'.card : ℝ) * (V'.card : ℝ) ≤
          ((B a).card : ℝ) * (V'.card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hBb_le_V (Nat.cast_nonneg (B a).card)
        linarith
      exact le_of_mul_le_mul_right hmul hV'_pos
    have h2 : p' / (10 * M ^ 2) * (m : ℝ) < (p' / (8 * M ^ 2)) * (V'.card : ℝ) := by
      have h56 := mul_lt_mul_of_pos_left hV'_gt (by positivity : 0 < p' / (8 * M ^ 2))
      have hcoef : p' / (10 * M ^ 2) * (m : ℝ) ≤ p' / (8 * M ^ 2) * ((5 / 6 : ℝ) * (m : ℝ)) := by
        have : p' / (8 * M ^ 2) * ((5 / 6 : ℝ) * (m : ℝ)) = (5 / 48 : ℝ) * (p' / M ^ 2 * (m : ℝ)) := by ring
        have : p' / (10 * M ^ 2) * (m : ℝ) = (1 / 10 : ℝ) * (p' / M ^ 2 * (m : ℝ)) := by ring
        have hpos : 0 < p' / M ^ 2 * (m : ℝ) := by positivity
        linarith
      linarith
    linarith
  have hBa_pos : 1 ≤ (B a).card := by
    have : (0 : ℝ) < ((B a).card : ℝ) := lt_trans (by positivity) hBa_lb
    exact_mod_cast this
  -- Step 4: Construct (A_box, B_box) by rebalancing when a ≠ b (or B_box = ∅ when a = b)
  have hcase_ab : B a = B b ∨ Disjoint (B a) (B b) := by
    by_cases hab : a = b
    · left; rw [hab]
    · right; exact hB_disj a b hab
  rcases paired_box_rebalance G' hp'_pos hM_pos hm_pos (B a) (B b) hcase_ab hab_le hBa_pos hBa_lb hdens with
    ⟨A_box, B_box, hdisj, hA_sub, hB_sub, hW2, hW_lb, hW_dens⟩
  have hRsq : (R_rad / (L : ℝ)) ^ 2 = 6 * (r : ℝ) / ((m : ℝ) * (L : ℝ) ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  refine ⟨A_box, B_box, hdisj, hW2, hW_lb, hW_dens, fun U' hU'_sub y hyA hyB =>
    paired_box_hereditary_spectral_cap G' hm_pos hL_pos hp'_pos hRsq u hu_quad A_box B_box hdisj
      (mid a) (mid b) (fun i hi => hB_rad a i (hA_sub hi)) (fun i hi => hB_rad b i (hB_sub hi))
      U' hU'_sub y hyA hyB⟩

/-- Helper (step invariant of `Lemma G2.3`): any `H ⊆ Fin m''` after `i` fixed-scale DI steps
satisfies `|H| ≥ m_sub = (1/9) c_1^{2 E_tgt} m''` with zero extra `p`-loss. -/
lemma g2_3_step_invariant {m'' : ℕ}
    (G'' : SimpleGraph (Fin m'')) [DecidableRel G''.Adj]
    {E_2 γ_0 ε_0 c_1 : ℝ}
    (hγ0_pos : 0 < γ_0) (hγ0_lt1 : γ_0 < 1) (hε0_pos : 0 < ε_0)
    (hc1_pos : 0 < c_1) (hp''_pos : 0 < combDensity G'' Finset.univ)
    (hac : HasAllScaleCap G'' Finset.univ E_2)
    (hE2_ge : 2 * (Real.log (1 / γ_0) / Real.log (1 + ε_0)) ≤ E_2)
    (hm''_pos : (0 : ℝ) < (m'' : ℝ))
    (Q : Finset (Fin m''))
    (hQ_size : (1 / 3 : ℝ) * (m'' : ℝ) ≤ (Q.card : ℝ))
    (i : ℕ) (H : Finset (Fin m'')) (hH2 : 2 ≤ H.card)
    (hH_card : γ_0 ^ i * (Q.card : ℝ) ≤ (H.card : ℝ))
    (hH_dens : (1 + ε_0) ^ i * c_1 * combDensity G'' Finset.univ ≤ combDensity G'' H) :
    (1 / 9 : ℝ) * c_1 ^ (2 * (Real.log (1 / γ_0) / Real.log (1 + ε_0))) * (m'' : ℝ) ≤ (H.card : ℝ) := by
  set p'' : ℝ := combDensity G'' Finset.univ
  set E_tgt : ℝ := Real.log (1 / γ_0) / Real.log (1 + ε_0)
  have hlog1g_pos : 0 < Real.log (1 / γ_0) := Real.log_pos ((one_lt_div hγ0_pos).mpr hγ0_lt1)
  have hlog1e_pos : 0 < Real.log (1 + ε_0) := Real.log_pos (by linarith)
  have hEtgt_pos : 0 < E_tgt := div_pos hlog1g_pos hlog1e_pos
  have hE2_pos : 0 < E_2 := by linarith
  set γ_Q : ℝ := (Q.card : ℝ) / (m'' : ℝ)
  have hγQ_ge : 1 / 3 ≤ γ_Q := (le_div_iff₀ hm''_pos).mpr hQ_size
  have hγQ_le1 : γ_Q ≤ 1 := (div_le_one hm''_pos).mpr (by
    have := Finset.card_le_univ Q; rw [Fintype.card_fin] at this; exact_mod_cast this)
  have hγQ_pos : 0 < γ_Q := by linarith
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := by positivity
  have hH2r : (2 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH2
  have hH_den : 0 < (H.card : ℝ) * ((H.card : ℝ) - 1) := by nlinarith only [hH2r]
  have hcap := hac H (Finset.subset_univ H) hH2
  rw [Finset.card_univ, Fintype.card_fin] at hcap
  have hdH_le : combDensity G'' H ≤ p'' * ((m'' : ℝ) / (H.card : ℝ)) ^ (1 / E_2) := by
    unfold combDensity; exact (div_le_iff₀ hH_den).mpr hcap
  have hrat_le : (m'' : ℝ) / (H.card : ℝ) ≤ (γ_Q * γ_0 ^ i)⁻¹ := by
    have hprod_eq : γ_0 ^ i * (Q.card : ℝ) = γ_Q * γ_0 ^ i * (m'' : ℝ) := by
      dsimp [γ_Q]; field_simp [hm''_pos.ne']
    rw [hprod_eq] at hH_card
    rw [inv_eq_one_div, div_le_div_iff₀ hH_pos (by positivity)]
    linarith only [hH_card]
  have hpow_le : ((m'' : ℝ) / (H.card : ℝ)) ^ (1 / E_2) ≤ (γ_Q * γ_0 ^ i) ^ (-(1 / E_2)) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hrat_le (by positivity)
  have hcancel_p : (1 + ε_0) ^ i * c_1 ≤ γ_Q ^ (-(1 / E_2)) * (γ_0 ^ i) ^ (-(1 / E_2)) := by
    have h1 : (1 + ε_0) ^ i * c_1 * p'' ≤ p'' * (γ_Q * γ_0 ^ i) ^ (-(1 / E_2)) :=
      le_trans hH_dens (le_trans hdH_le (mul_le_mul_of_nonneg_left hpow_le hp''_pos.le))
    have h2 : (1 + ε_0) ^ i * c_1 ≤ (γ_Q * γ_0 ^ i) ^ (-(1 / E_2)) :=
      le_of_mul_le_mul_right (by linarith only [h1, mul_comm p'' ((γ_Q * γ_0 ^ i) ^ (-(1 / E_2)))]) hp''_pos
    rwa [Real.mul_rpow hγQ_pos.le (pow_nonneg hγ0_pos.le i)] at h2
  have hγ0_le : (γ_0 ^ i) ^ (-(1 / E_2)) ≤ (1 + ε_0) ^ ((i : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (pow_pos hγ0_pos i), Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_pow, show Real.log γ_0 = -Real.log (1 / γ_0) by rw [one_div, Real.log_inv, neg_neg]]
    have h1 : Real.log (1 / γ_0) / E_2 ≤ Real.log (1 + ε_0) / 2 := by
      have hE : 2 * Real.log (1 / γ_0) ≤ E_2 * Real.log (1 + ε_0) := by
        have := (div_le_iff₀ hlog1e_pos).mp (show Real.log (1 / γ_0) / Real.log (1 + ε_0) ≤ E_2 / 2 by linarith only [hE2_ge])
        linarith only [this]
      rw [div_le_div_iff₀ hE2_pos (by norm_num)]; linarith only [hE]
    have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg i)
    have hl : (i : ℝ) * -Real.log (1 / γ_0) * -(1 / E_2) = (i : ℝ) * (Real.log (1 / γ_0) / E_2) := by ring
    have hr : Real.log (1 + ε_0) * ((i : ℝ) / 2) = (i : ℝ) * (Real.log (1 + ε_0) / 2) := by ring
    linarith only [hmul, hl, hr]
  have hhalf : (1 + ε_0) ^ ((i : ℝ) / 2) ≤ γ_Q ^ (-(1 / E_2)) / c_1 := by
    have h1 : (1 + ε_0) ^ ((i : ℝ) / 2) * (1 + ε_0) ^ ((i : ℝ) / 2) = (1 + ε_0) ^ i := by
      rw [← Real.rpow_add (by linarith), show (i : ℝ) / 2 + (i : ℝ) / 2 = (i : ℝ) by ring, Real.rpow_natCast]
    have h2 : (1 + ε_0) ^ ((i : ℝ) / 2) * ((1 + ε_0) ^ ((i : ℝ) / 2) * c_1) ≤
        (1 + ε_0) ^ ((i : ℝ) / 2) * γ_Q ^ (-(1 / E_2)) := by
      have hmul := mul_le_mul_of_nonneg_left hγ0_le (Real.rpow_nonneg hγQ_pos.le (-(1 / E_2)))
      have heq1 : (1 + ε_0) ^ ((i : ℝ) / 2) * ((1 + ε_0) ^ ((i : ℝ) / 2) * c_1) = (1 + ε_0) ^ i * c_1 := by
        rw [← mul_assoc, h1]
      have heq2 : (1 + ε_0) ^ ((i : ℝ) / 2) * γ_Q ^ (-(1 / E_2)) = γ_Q ^ (-(1 / E_2)) * (1 + ε_0) ^ ((i : ℝ) / 2) :=
        mul_comm _ _
      linarith only [hcancel_p, hmul, heq1, heq2]
    have h3 := le_of_mul_le_mul_left h2 (Real.rpow_pos_of_pos (by linarith) ((i : ℝ) / 2))
    exact (le_div_iff₀ hc1_pos).mpr h3
  have hpow2E := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hhalf (by positivity : 0 ≤ 2 * E_tgt)
  have hlhs_pow : ((1 + ε_0) ^ ((i : ℝ) / 2)) ^ (2 * E_tgt) = (γ_0 ^ i)⁻¹ := by
    rw [← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith)]
    have hexp : Real.log (1 + ε_0) * ((i : ℝ) / 2 * (2 * E_tgt)) = (i : ℝ) * Real.log (1 / γ_0) := by
      dsimp [E_tgt]; field_simp [hlog1e_pos.ne']
    rw [hexp, Real.exp_nat_mul, Real.exp_log (by positivity), one_div, inv_pow]
  have hrhs_pow : (γ_Q ^ (-(1 / E_2)) / c_1) ^ (2 * E_tgt) ≤ γ_Q⁻¹ * (c_1 ^ (2 * E_tgt))⁻¹ := by
    rw [Real.div_rpow (Real.rpow_nonneg hγQ_pos.le _) hc1_pos.le, ← Real.rpow_mul hγQ_pos.le,
        div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg hc1_pos.le _))
    have hexp_ge : -(1 : ℝ) ≤ -(1 / E_2) * (2 * E_tgt) := by
      have h1 : 2 * E_tgt / E_2 ≤ 1 := (div_le_one hE2_pos).mpr hE2_ge
      have : -(1 / E_2) * (2 * E_tgt) = -(2 * E_tgt / E_2) := by ring
      linarith only [h1, this]
    calc γ_Q ^ (-(1 / E_2) * (2 * E_tgt))
        ≤ γ_Q ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hγQ_pos hγQ_le1 hexp_ge
      _ = γ_Q⁻¹ := Real.rpow_neg_one γ_Q
  rw [hlhs_pow] at hpow2E
  have hγ0_lb : γ_Q * c_1 ^ (2 * E_tgt) ≤ γ_0 ^ i := by
    have h1 : (γ_0 ^ i)⁻¹ ≤ (γ_Q * c_1 ^ (2 * E_tgt))⁻¹ := by rw [mul_inv]; exact le_trans hpow2E hrhs_pow
    exact (inv_le_inv₀ (pow_pos hγ0_pos i) (by positivity)).mp h1
  have hQ_eq : (Q.card : ℝ) = γ_Q * (m'' : ℝ) := by dsimp [γ_Q]; field_simp [hm''_pos.ne']
  have hm_sub_le : (1 / 9 : ℝ) * c_1 ^ (2 * E_tgt) * (m'' : ℝ) ≤ γ_0 ^ i * (Q.card : ℝ) := by
    rw [hQ_eq]
    have hmul := mul_le_mul_of_nonneg_right hγ0_lb (mul_nonneg hγQ_pos.le hm''_pos.le)
    have h19 : (1 / 9 : ℝ) ≤ γ_Q ^ 2 := by nlinarith only [hγQ_ge]
    have h2 := mul_le_mul_of_nonneg_right h19 (mul_nonneg (Real.rpow_nonneg hc1_pos.le (2 * E_tgt)) hm''_pos.le)
    have heq1 : γ_Q * c_1 ^ (2 * E_tgt) * (γ_Q * (m'' : ℝ)) = γ_Q ^ 2 * (c_1 ^ (2 * E_tgt) * (m'' : ℝ)) := by ring
    have heq2 : (1 / 9 : ℝ) * (c_1 ^ (2 * E_tgt) * (m'' : ℝ)) = (1 / 9 : ℝ) * c_1 ^ (2 * E_tgt) * (m'' : ℝ) := by ring
    linarith only [hmul, h2, heq1, heq2]
  exact le_trans hm_sub_le hH_card

/-- **Lemma 3.4 (`Lemma G2.3` — General Subcase 1 Single-Box DI Termination With Zero Extra `p`-Loss):**
On `G''` obeying `(AC)` at `E_2 ≥ 2 E_tgt`, starting from any `Q ⊆ Fin m''` with `|Q| ≥ (1/3) m''`
and `d(G''[Q]) ≥ c_1 p''`, fixed-scale DI at `(γ_0, ε_0)` halts at `T ⊆ Q` obeying:
`m_T ≥ m_sub := (1/9) c_1^{2 E_tgt} m''`, `p_T ≥ c_1 p''`, `(m_T - 1) p_T ≥ (39/40) c_1 m_sub p''`,
and the fixed-scale discrete cap `(γ_0, ε_0)` on `T`. -/
theorem lemma_g2_3_single_box_di_termination {m'' : ℕ}
    (G'' : SimpleGraph (Fin m'')) [DecidableRel G''.Adj]
    {E_2 γ_0 ε_0 c_1 : ℝ}
    (hγ0_pos : 0 < γ_0) (hγ0_lt1 : γ_0 < 1) (hε0_pos : 0 < ε_0)
    (hc1_pos : 0 < c_1) (hc1_le1 : c_1 ≤ 1)
    (hp''_pos : 0 < combDensity G'' Finset.univ)
    (hac : HasAllScaleCap G'' Finset.univ E_2)
    (hE2_ge : 2 * (Real.log (1 / γ_0) / Real.log (1 + ε_0)) ≤ E_2)
    (Q : Finset (Fin m''))
    (hQ_size : (1 / 3 : ℝ) * (m'' : ℝ) ≤ (Q.card : ℝ))
    (hQ_dens : c_1 * combDensity G'' Finset.univ ≤ combDensity G'' Q)
    (hm_sub_40 : (40 : ℝ) ≤ (1 / 9 : ℝ) * c_1 ^ (2 * (Real.log (1 / γ_0) / Real.log (1 + ε_0))) * (m'' : ℝ))
    (hm_sub_2g : 2 / γ_0 ≤ (1 / 9 : ℝ) * c_1 ^ (2 * (Real.log (1 / γ_0) / Real.log (1 + ε_0))) * (m'' : ℝ)) :
    let E_tgt : ℝ := Real.log (1 / γ_0) / Real.log (1 + ε_0)
    let m_sub : ℝ := (1 / 9 : ℝ) * c_1 ^ (2 * E_tgt) * (m'' : ℝ)
    ∃ T : Finset (Fin m''),
      T ⊆ Q ∧
      m_sub ≤ (T.card : ℝ) ∧
      40 ≤ T.card ∧
      c_1 * combDensity G'' Finset.univ ≤ combDensity G'' T ∧
      (39 / 40 : ℝ) * c_1 * m_sub * combDensity G'' Finset.univ ≤
        ((T.card : ℝ) - 1) * combDensity G'' T ∧
      ∀ S : Finset (Fin m''), S ⊆ T → γ_0 * (T.card : ℝ) ≤ (S.card : ℝ) →
        (doubleEdgeCount G'' S : ℝ) ≤
          (1 + ε_0) * combDensity G'' T * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
  classical
  intro E_tgt m_sub
  set p'' : ℝ := combDensity G'' Finset.univ
  have hlog1g_pos : 0 < Real.log (1 / γ_0) := Real.log_pos ((one_lt_div hγ0_pos).mpr hγ0_lt1)
  have hlog1e_pos : 0 < Real.log (1 + ε_0) := Real.log_pos (by linarith)
  have hEtgt_pos : 0 < E_tgt := div_pos hlog1g_pos hlog1e_pos
  have hm_sub_40' : (40 : ℝ) ≤ m_sub := hm_sub_40
  have hm_sub_2g' : 2 / γ_0 ≤ m_sub := hm_sub_2g
  have hm_sub_pos : 0 < m_sub := by linarith only [hm_sub_40']
  have hm''_pos : (0 : ℝ) < (m'' : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : m'' = 0 := by exact_mod_cast (le_antisymm hle (Nat.cast_nonneg m''))
    subst h0; simp only [Nat.cast_zero, mul_zero] at hm_sub_40; linarith only [hm_sub_40]
  -- Strong induction on H.card
  have hind : ∀ c : ℕ, ∀ (i : ℕ) (H : Finset (Fin m'')), H.card = c →
      H ⊆ Q → 2 ≤ H.card →
      γ_0 ^ i * (Q.card : ℝ) ≤ (H.card : ℝ) →
      (1 + ε_0) ^ i * c_1 * p'' ≤ combDensity G'' H →
      ∃ T : Finset (Fin m''),
        T ⊆ Q ∧ m_sub ≤ (T.card : ℝ) ∧ c_1 * p'' ≤ combDensity G'' T ∧
        ∀ S : Finset (Fin m''), S ⊆ T → γ_0 * (T.card : ℝ) ≤ (S.card : ℝ) →
          (doubleEdgeCount G'' S : ℝ) ≤
            (1 + ε_0) * combDensity G'' T * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro i H hc hHQ hH2 hH_card hH_dens
      have hH_ge_sub : m_sub ≤ (H.card : ℝ) :=
        g2_3_step_invariant G'' hγ0_pos hγ0_lt1 hε0_pos hc1_pos hp''_pos hac hE2_ge hm''_pos Q hQ_size
          i H hH2 hH_card hH_dens
      by_cases hcap : ∀ S : Finset (Fin m''), S ⊆ H → γ_0 * (H.card : ℝ) ≤ (S.card : ℝ) →
          (doubleEdgeCount G'' S : ℝ) ≤
            (1 + ε_0) * combDensity G'' H * ((S.card : ℝ) * ((S.card : ℝ) - 1))
      · have h1e_ge1 : 1 ≤ (1 + ε_0) ^ i := one_le_pow₀ (by linarith only [hε0_pos])
        have hdH_ge : c_1 * p'' ≤ combDensity G'' H := by
          have := mul_le_mul_of_nonneg_right h1e_ge1 (mul_nonneg hc1_pos.le hp''_pos.le)
          linarith only [this, hH_dens]
        exact ⟨H, hHQ, hH_ge_sub, hdH_ge, hcap⟩
      · push Not at hcap
        rcases hcap with ⟨S, hSH, hS_card, hS_viol⟩
        have hS2r : (2 : ℝ) ≤ (S.card : ℝ) := by
          have h1 : 2 ≤ γ_0 * m_sub := ((div_le_iff₀ hγ0_pos).mp hm_sub_2g').trans_eq (mul_comm _ _)
          have h2 := mul_le_mul_of_nonneg_left hH_ge_sub hγ0_pos.le
          linarith only [h1, h2, hS_card]
        have hS2 : 2 ≤ S.card := by exact_mod_cast hS2r
        have hS_den : 0 < (S.card : ℝ) * ((S.card : ℝ) - 1) := by nlinarith only [hS2r]
        have hdS_gt : (1 + ε_0) * combDensity G'' H < combDensity G'' S := by
          unfold combDensity; exact (lt_div_iff₀ hS_den).mpr hS_viol
        have hdH_pos : 0 < combDensity G'' H := lt_of_lt_of_le (by positivity) hH_dens
        have hS_ne : S ≠ H := by
          intro heq; subst heq; nlinarith only [hdS_gt, hε0_pos, hdH_pos]
        have hS_lt_c : S.card < c := by
          rw [← hc]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSH, hS_ne⟩)
        have hS_card' : γ_0 ^ (i + 1) * (Q.card : ℝ) ≤ (S.card : ℝ) := by
          rw [pow_succ', mul_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left hH_card hγ0_pos.le) hS_card
        have hS_dens' : (1 + ε_0) ^ (i + 1) * c_1 * p'' ≤ combDensity G'' S := by
          rw [pow_succ', mul_assoc (1 + ε_0), mul_assoc (1 + ε_0)]
          exact le_trans (mul_le_mul_of_nonneg_left hH_dens (by linarith only [hε0_pos] : 0 ≤ 1 + ε_0)) hdS_gt.le
        exact ih S.card hS_lt_c (i + 1) S rfl (hSH.trans hHQ) hS2 hS_card' hS_dens'
  have hQ2 : 2 ≤ Q.card := by
    have h1 : (40 : ℝ) ≤ (Q.card : ℝ) := by
      have hc1_le : c_1 ^ (2 * E_tgt) ≤ 1 := Real.rpow_le_one hc1_pos.le hc1_le1 (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hc1_le hm''_pos.le
      have : m_sub ≤ (1 / 3 : ℝ) * (m'' : ℝ) := by dsimp only [m_sub]; linarith only [hmul, hm''_pos]
      linarith only [hm_sub_40', this, hQ_size]
    exact_mod_cast (by linarith only [h1] : (2 : ℝ) ≤ (Q.card : ℝ))
  rcases hind Q.card 0 Q rfl subset_rfl hQ2 (by simp) (by simpa using hQ_dens) with
    ⟨T, hTQ, hT_sub, hT_dens, hT_cap⟩
  have hT40r : (40 : ℝ) ≤ (T.card : ℝ) := le_trans hm_sub_40' hT_sub
  have hT40 : 40 ≤ T.card := by exact_mod_cast hT40r
  have hprod : (39 / 40 : ℝ) * c_1 * m_sub * p'' ≤ ((T.card : ℝ) - 1) * combDensity G'' T := by
    have hm1 : (39 / 40 : ℝ) * (T.card : ℝ) ≤ (T.card : ℝ) - 1 := by linarith only [hT40r]
    have h1 : (39 / 40 : ℝ) * m_sub ≤ (T.card : ℝ) - 1 := by linarith only [hm1, hT_sub]
    have hmul := mul_le_mul h1 hT_dens (by positivity) (by linarith only [hT40r])
    have heq : (39 / 40 : ℝ) * m_sub * (c_1 * p'') = (39 / 40 : ℝ) * c_1 * m_sub * p'' := by ring
    linarith only [hmul, heq]
  exact ⟨T, hTQ, hT_sub, hT40, hT_dens, hprod, hT_cap⟩

/-- **Lemma 3.4(b) (`Lemma G2.3` Subcase 1a Density):**
For `m'' > 4462`, `E_2 ≥ 244`, `HasAllScaleCap G'' univ E_2`, any subset `Q` with `|Q| ≥ (2/3) m''`
obeys `combDensity G'' Q > 0.45 * combDensity G'' univ`. -/
lemma lemma_g2_3_subcase1a_density {m'' : ℕ} (hm : (4462 : ℝ) < (m'' : ℝ))
    (G'' : SimpleGraph (Fin m'')) [DecidableRel G''.Adj]
    {E_2 : ℝ} (hE2 : 244 ≤ E_2)
    (hp''_pos : 0 < combDensity G'' Finset.univ)
    (hac : HasAllScaleCap G'' Finset.univ E_2)
    (Q : Finset (Fin m'')) (hQ : (2 / 3 : ℝ) * (m'' : ℝ) ≤ (Q.card : ℝ)) :
    (0.45 : ℝ) * combDensity G'' Finset.univ < combDensity G'' Q := by
  have hm_ge2 : 2 ≤ m'' := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (m'' : ℝ))
  have hm_pos : 0 < m'' := by omega
  have hm_r_pos : (0 : ℝ) < (m'' : ℝ) := by linarith
  set p'' : ℝ := combDensity G'' Finset.univ
  set ρ'' : ℝ := quadDensity G'' Finset.univ
  have hρ''_eq : ρ'' = ((m'' : ℝ) - 1) / (m'' : ℝ) * p'' := by
    dsimp [ρ'', p'']
    have h := quadDensity_eq_combDensity G'' Finset.univ (by simpa using hm_ge2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [h]; field_simp [hm_r_pos.ne']
  have hρ''_def : ρ'' = (∑ i : Fin m'', ∑ j : Fin m'', adjMat G'' i j) / ((m'' : ℝ) ^ 2) := by
    dsimp [ρ'', quadDensity]; rw [Fintype.card_fin, doubleEdgeCount_cast_eq_sum_adjMat]
  have hρ''_pos : 0 < ρ'' := by rw [hρ''_eq]; exact mul_pos (div_pos (by linarith) hm_r_pos) hp''_pos
  have hac244 := hasAllScaleCap_mono_E G'' (by norm_num : (0 : ℝ) < 244) hE2 hac
  -- (8/3)^(1/244) < 1 + 0.0042 (using 8/3 < e and exp(x) ≤ 1/(1-x))
  have hdisc : ∀ S : Finset (Fin m''), (3 / 8 : ℝ) * (m'' : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G'' S : ℝ) ≤ (1 + 0.0042) * p'' * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    intro S hS
    have hraw := hasAllScaleCap_to_fixed_cap G'' (by norm_num : (0 : ℝ) < 244)
      (by norm_num : (0 : ℝ) < 3 / 8) (by linarith) hac244 S hS
    have hpow : (1 / (3 / 8 : ℝ)) ^ (1 / (244 : ℝ)) ≤ 1 + 0.0042 := by
      rw [show (1 / (3 / 8 : ℝ)) = 8 / 3 by norm_num, Real.rpow_def_of_pos (by norm_num)]
      have hlog83 : Real.log (8 / 3 : ℝ) < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
      have harg : Real.log (8 / 3 : ℝ) * (1 / 244) ≤ 1 / 244 := by linarith
      have hexp1 : Real.exp (1 / 244 : ℝ) ≤ 244 / 243 := by
        have hneg := Real.add_one_le_exp (-(1 / 244 : ℝ))
        rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at hneg
        linarith
      have hexp := le_trans (Real.exp_le_exp.mpr harg) hexp1
      linarith
    have hfac : 0 ≤ p'' * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
      have : (2 : ℝ) ≤ (S.card : ℝ) := by linarith
      exact mul_nonneg hp''_pos.le (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_right hpow hfac
    linarith
  have htail : ((3 / 8 : ℝ) / (1 / 2)) ^ 2 * ((m'' : ℝ) ^ 2 / 2) *
      Real.exp (-2 * ((1 / 2 : ℝ) - 3 / 8) ^ 2 * (m'' : ℝ)) ≤ 0.0001 := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (m'' : ℝ) / 4462 by positivity)
    rw [Real.log_div hm_r_pos.ne' (by norm_num)] at hlog
    have hdiff : 2 * Real.log (m'' : ℝ) - (m'' : ℝ) / 32 ≤ 2 * Real.log 4462 - 30 := by linarith
    have hexp := Real.exp_le_exp.mpr hdiff
    have hlhs : Real.exp (2 * Real.log (m'' : ℝ) - (m'' : ℝ) / 32) =
        (m'' : ℝ) ^ 2 * Real.exp (-(m'' : ℝ) / 32) := by
      rw [sub_eq_add_neg, Real.exp_add, neg_div,
          show 2 * Real.log (m'' : ℝ) = ((2 : ℕ) : ℝ) * Real.log (m'' : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hm_r_pos]
    have hrhs : Real.exp (2 * Real.log 4462 - 30) = 4462 ^ 2 / Real.exp 30 := by
      rw [Real.exp_sub, show 2 * Real.log 4462 = ((2 : ℕ) : ℝ) * Real.log 4462 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have he30 : (8000000000000 : ℝ) < Real.exp 30 := by
      rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 : (27 / 10 : ℝ) ^ 30 < Real.exp 1 ^ 30 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      have h2 : (8000000000000 : ℝ) < (27 / 10 : ℝ) ^ 30 := by norm_num
      linarith
    have hq : (4462 : ℝ) ^ 2 / Real.exp 30 ≤ 0.0001 := by rw [div_le_iff₀ (Real.exp_pos _)]; linarith
    have hcoeff : ((3 / 8 : ℝ) / (1 / 2)) ^ 2 * ((m'' : ℝ) ^ 2 / 2) *
        Real.exp (-2 * ((1 / 2 : ℝ) - 3 / 8) ^ 2 * (m'' : ℝ)) =
        (9 / 32 : ℝ) * ((m'' : ℝ) ^ 2 * Real.exp (-(m'' : ℝ) / 32)) := by
      have : -2 * ((1 / 2 : ℝ) - 3 / 8) ^ 2 * (m'' : ℝ) = -(m'' : ℝ) / 32 := by ring
      rw [this]; ring
    rw [hcoeff]; linarith
  have hcap := lemma3_2_bernoulli_cap_general hm_ge2 G'' (by norm_num : (0 : ℝ) < 3 / 8)
    (by norm_num : (3 / 8 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 0.0042) hp''_pos hdisc htail
  have hQ_pos : 0 < Q.card := by
    have : (0 : ℝ) < (Q.card : ℝ) := lt_of_lt_of_le (by positivity) hQ
    exact_mod_cast this
  have hQ_le : Q.card ≤ m'' := by have := Finset.card_le_univ Q; rwa [Fintype.card_fin] at this
  have hρQ_gt : (0.48 : ℝ) * ρ'' < quadDensity G'' Q := by
    rcases hQ_le.eq_or_lt with hEq | hLt
    · have hU : Q = Finset.univ := Finset.eq_univ_of_card Q (by rwa [Fintype.card_fin])
      rw [hU]; dsimp [ρ'']; linarith
    · have hcap' : HasFractionalCap (adjMat G'') (1 / 2) ((1 + (0.0042 + 0.0001)) * ρ'') := by
        dsimp [ρ'']; rwa [add_assoc] at hcap
      have hη_le3 : 1 - (Q.card : ℝ) / (m'' : ℝ) ≤ 1 / 3 := by
        have : (2 / 3 : ℝ) ≤ (Q.card : ℝ) / (m'' : ℝ) := (le_div_iff₀ hm_r_pos).mpr hQ
        linarith only [this]
      have hbw := lemma2_1_unconditional_closed_form hm_pos (adjMat G'') (adjMat_symm G'')
        (adjMat_nonneg G'') 0 (1 / 2) (0.0042 + 0.0001) le_rfl (by norm_num) (by norm_num)
        ρ'' hρ''_def hρ''_pos hcap' Q hQ_pos hη_le3
      dsimp only at hbw
      have hsh_eq : shiftedDensity (adjMat G'') 0 Q = quadDensity G'' Q := by
        unfold shiftedDensity quadDensity
        simp only [shiftedMat, ite_self, sub_zero]
        rw [doubleEdgeCount_cast_eq_sum_adjMat]
      rw [hsh_eq] at hbw
      set η : ℝ := 1 - (Q.card : ℝ) / (m'' : ℝ)
      have hη_le : η ≤ 1 / 3 := by
        dsimp [η]; have : (2 / 3 : ℝ) ≤ (Q.card : ℝ) / (m'' : ℝ) := (le_div_iff₀ hm_r_pos).mpr hQ
        linarith
      have hη_pos : 0 < η := by
        dsimp [η]; have : (Q.card : ℝ) / (m'' : ℝ) < 1 := (div_lt_one hm_r_pos).mpr (by exact_mod_cast hLt)
        linarith
      have hr1 : η / (1 - η) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hr2 : (1 + η) / (1 - η) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hsq1 : (η / (1 - η)) ^ 2 ≤ (1 / 2) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hη_pos.le (by linarith)) hr1 2
      have hsq2 : ((1 + η) / (1 - η)) ^ 2 ≤ 2 ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hr2 2
      have hdiv_gt : (0.48 : ℝ) < quadDensity G'' Q / ρ'' := by
        simp only [zero_div, sub_zero] at hbw; nlinarith
      exact (lt_div_iff₀ hρ''_pos).mp hdiv_gt
  have hQ2 : 2 ≤ Q.card := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Q.card : ℝ))
  have hd_ge_ρ : quadDensity G'' Q ≤ combDensity G'' Q := by
    rw [quadDensity_eq_combDensity G'' Q hQ2]
    have hle1 : 1 - 1 / (Q.card : ℝ) ≤ 1 := by linarith [div_pos one_pos (show (0 : ℝ) < (Q.card : ℝ) by positivity)]
    have hd0 := combDensity_nonneg G'' Q hQ2
    nlinarith only [hle1, hd0]
  have h4461 : (4461 / 4462 : ℝ) ≤ ((m'' : ℝ) - 1) / (m'' : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hm_r_pos]; linarith
  have h1 : (0.45 : ℝ) * p'' < (0.48 : ℝ) * ρ'' := by rw [hρ''_eq]; nlinarith
  linarith

/-- Helper: `ℓ²` Minkowski triangle inequality `√(∑ (a_i + b_i)^2) ≤ √(∑ a_i^2) + √(∑ b_i^2)`. -/
lemma sqrt_sum_add_sq_le {α : Type*} (s : Finset α) (a b : α → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  have ha0 : 0 ≤ ∑ i ∈ s, (a i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb0 : 0 ≤ ∑ i ∈ s, (b i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hcross : ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
    rw [← Real.sqrt_mul ha0]; exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
      (∑ i ∈ s, (a i) ^ 2) + 2 * (∑ i ∈ s, a i * b i) + ∑ i ∈ s, (b i) ^ 2 := by
    have ht : ∀ i, (a i + b i) ^ 2 = (a i) ^ 2 + 2 * (a i * b i) + (b i) ^ 2 := fun _ => by ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs : (Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2)) ^ 2 =
      (∑ i ∈ s, (a i) ^ 2) + 2 * (Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2)) +
      ∑ i ∈ s, (b i) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0]; ring
  linarith

/-- Helper (Steps 3–4 of `Lemma G2.4`): unified block norm-squared bound for `v_shift` on `Q ∈ {A', B'}`
with fraction `q_frac ∈ {γ, 1 - γ}` and complement fraction `r_frac = 1 - q_frac`. -/
lemma g2_4_block_norm_sq {m'' : ℕ} (G'' : SimpleGraph (Fin m'')) [DecidableRel G''.Adj]
    (Q : Finset (Fin m'')) {q_frac r_frac s dbar c_1 V_Q : ℝ}
    (hm_pos : (0 : ℝ) < (m'' : ℝ)) (hdbar_pos : 0 < dbar) (hc1_pos : 0 < c_1)
    (hq_pos : 0 < q_frac) (hr_pos : 0 < r_frac)
    (hs_pos : 0 < s) (hs_sq : s ^ 2 = q_frac * r_frac * (m'' : ℝ))
    (hVQ_def : V_Q = (∑ i ∈ Q, (degZ G'' i) ^ 2) / (m'' : ℝ))
    (hdbar_eq : dbar = ((m'' : ℝ) - 1) * combDensity G'' Finset.univ)
    (hde_Q : (doubleEdgeCount G'' Q : ℝ) < (40 / 39 : ℝ) * q_frac ^ 2 * c_1 * (m'' : ℝ) * dbar) :
    ∑ i ∈ Q, ((degIn G'' Q i : ℝ) / s - (q_frac / s) * (degZ G'' i * dbar)) ^ 2 ≤
      (26 * (40 / 39 : ℝ) * (q_frac / r_frac) * c_1 +
        1.04 * ((1 + q_frac) ^ 2 / (q_frac * r_frac)) * V_Q) * dbar ^ 2 := by
  have hVQ_nonneg : 0 ≤ V_Q := by rw [hVQ_def]; exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hm_pos.le
  set D2Q : ℝ := ∑ i ∈ Q, (degIn G'' Q i : ℝ) ^ 2
  have hD2Q_nonneg : 0 ≤ D2Q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  set X_Q : ℝ := Real.sqrt D2Q / (Real.sqrt (m'' : ℝ) * dbar)
  have hXQ_nonneg : 0 ≤ X_Q := by dsimp [X_Q]; positivity
  have hXQ_le : X_Q ≤ Real.sqrt V_Q + Real.sqrt (40 / 39 : ℝ) * q_frac * Real.sqrt c_1 := by
    have hsum_dQ : ∑ i ∈ Q, (degIn G'' Q i : ℝ) = (doubleEdgeCount G'' Q : ℝ) := by
      unfold doubleEdgeCount; rw [Nat.cast_sum]
    have hD2_ub : D2Q ≤ (40 / 39 : ℝ) * q_frac ^ 2 * c_1 * (m'' : ℝ) * dbar ^ 2 +
        Real.sqrt D2Q * (Real.sqrt ((m'' : ℝ) * V_Q) * dbar) := by
      have hle1 : D2Q ≤ ∑ i ∈ Q, (degIn G'' Q i : ℝ) * (degIn G'' Finset.univ i : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [sq]
        have hd_le : degIn G'' Q i ≤ degIn G'' Finset.univ i :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ Q))
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd_le) (Nat.cast_nonneg _)
      have hsplit_u : ∑ i ∈ Q, (degIn G'' Q i : ℝ) * (degIn G'' Finset.univ i : ℝ) =
          dbar * (∑ i ∈ Q, (degIn G'' Q i : ℝ)) +
          dbar * ∑ i ∈ Q, (degIn G'' Q i : ℝ) * degZ G'' i := by
        have ht : ∀ i ∈ Q, (degIn G'' Q i : ℝ) * (degIn G'' Finset.univ i : ℝ) =
            dbar * (degIn G'' Q i : ℝ) + dbar * ((degIn G'' Q i : ℝ) * degZ G'' i) := by
          intro i _
          have hdegZ : degZ G'' i * dbar = (degIn G'' Finset.univ i : ℝ) - dbar := by
            unfold degZ; rw [← hdbar_eq]; field_simp [hdbar_pos.ne']
          have hdeg_eq : (degIn G'' Finset.univ i : ℝ) = dbar + degZ G'' i * dbar := by linarith only [hdegZ]
          rw [hdeg_eq]; ring
        rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Q (fun i => (degIn G'' Q i : ℝ)) (fun i => degZ G'' i)
      have hsum_Z2 : ∑ i ∈ Q, (degZ G'' i) ^ 2 = (m'' : ℝ) * V_Q := by
        rw [hVQ_def]; field_simp [hm_pos.ne']
      rw [hsum_Z2] at hcs
      have hcross : ∑ i ∈ Q, (degIn G'' Q i : ℝ) * degZ G'' i ≤
          Real.sqrt D2Q * Real.sqrt ((m'' : ℝ) * V_Q) := by
        rw [← Real.sqrt_mul hD2Q_nonneg]; exact Real.le_sqrt_of_sq_le hcs
      have h1 : dbar * (∑ i ∈ Q, (degIn G'' Q i : ℝ)) ≤ (40 / 39 : ℝ) * q_frac ^ 2 * c_1 * (m'' : ℝ) * dbar ^ 2 := by
        rw [hsum_dQ]
        have hmul := mul_le_mul_of_nonneg_left hde_Q.le hdbar_pos.le
        have heq : dbar * ((40 / 39 : ℝ) * q_frac ^ 2 * c_1 * (m'' : ℝ) * dbar) =
            (40 / 39 : ℝ) * q_frac ^ 2 * c_1 * (m'' : ℝ) * dbar ^ 2 := by ring
        linarith only [hmul, heq]
      have h2 := mul_le_mul_of_nonneg_left hcross hdbar_pos.le
      have heq2 : dbar * (Real.sqrt D2Q * Real.sqrt ((m'' : ℝ) * V_Q)) =
          Real.sqrt D2Q * (Real.sqrt ((m'' : ℝ) * V_Q) * dbar) := by ring
      linarith only [hle1, hsplit_u, h1, h2, heq2]
    have hquad_X : X_Q ^ 2 ≤ Real.sqrt V_Q * X_Q + (40 / 39 : ℝ) * q_frac ^ 2 * c_1 := by
      have hdiv := div_le_div_of_nonneg_right hD2_ub (show 0 ≤ (m'' : ℝ) * dbar ^ 2 by positivity)
      have hlhs : D2Q / ((m'' : ℝ) * dbar ^ 2) = X_Q ^ 2 := by
        dsimp [X_Q]; rw [div_pow, mul_pow, Real.sq_sqrt hD2Q_nonneg, Real.sq_sqrt hm_pos.le]
      have hrhs : ((40 / 39 : ℝ) * q_frac ^ 2 * c_1 * (m'' : ℝ) * dbar ^ 2 +
          Real.sqrt D2Q * (Real.sqrt ((m'' : ℝ) * V_Q) * dbar)) / ((m'' : ℝ) * dbar ^ 2) =
          Real.sqrt V_Q * X_Q + (40 / 39 : ℝ) * q_frac ^ 2 * c_1 := by
        dsimp [X_Q]; rw [Real.sqrt_mul hm_pos.le]
        have hsqm_ne : Real.sqrt (m'' : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        field_simp [hm_pos.ne', hdbar_pos.ne', hsqm_ne]
        ring_nf; rw [Real.sq_sqrt hm_pos.le]
      linarith only [hdiv, hlhs, hrhs]
    by_contra hgt; push Not at hgt
    set a_q : ℝ := Real.sqrt V_Q
    set b_q : ℝ := Real.sqrt (40 / 39 : ℝ) * q_frac * Real.sqrt c_1
    have ha0 : 0 ≤ a_q := Real.sqrt_nonneg V_Q
    have hb0 : 0 ≤ b_q := by dsimp [b_q]; positivity
    have hsq : b_q ^ 2 = (40 / 39 : ℝ) * q_frac ^ 2 * c_1 := by
      dsimp [b_q]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hc1_pos.le]
    nlinarith only [hquad_X, hgt, hsq, hXQ_nonneg, ha0, hb0]
  have hqr_pos : 0 < q_frac * r_frac := mul_pos hq_pos hr_pos
  have hs_eq : s = Real.sqrt (q_frac * r_frac) * Real.sqrt (m'' : ℝ) := by
    have h1 : s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
    rw [h1, hs_sq, Real.sqrt_mul hqr_pos.le]
  have hnorm_vQ : Real.sqrt (∑ i ∈ Q, ((degIn G'' Q i : ℝ) / s - (q_frac / s) * (degZ G'' i * dbar)) ^ 2) ≤
      (Real.sqrt ((40 / 39 : ℝ) * (q_frac / r_frac) * c_1) +
        ((1 + q_frac) / Real.sqrt (q_frac * r_frac)) * Real.sqrt V_Q) * dbar := by
    have heq : ∑ i ∈ Q, ((degIn G'' Q i : ℝ) / s - (q_frac / s) * (degZ G'' i * dbar)) ^ 2 =
        ∑ i ∈ Q, ((degIn G'' Q i : ℝ) / s + (-(q_frac / s) * (degZ G'' i * dbar))) ^ 2 :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [heq]
    have htri := sqrt_sum_add_sq_le Q (fun i => (degIn G'' Q i : ℝ) / s)
      (fun i => -(q_frac / s) * (degZ G'' i * dbar))
    have hpart1 : Real.sqrt (∑ i ∈ Q, ((degIn G'' Q i : ℝ) / s) ^ 2) =
        (X_Q / Real.sqrt (q_frac * r_frac)) * dbar := by
      have h1 : ∑ i ∈ Q, ((degIn G'' Q i : ℝ) / s) ^ 2 = D2Q / s ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]; rfl
      rw [h1, Real.sqrt_div hD2Q_nonneg, Real.sqrt_sq hs_pos.le, hs_eq]
      dsimp [X_Q]
      field_simp [(Real.sqrt_pos.mpr hqr_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne', hdbar_pos.ne']
    have hpart2 : Real.sqrt (∑ i ∈ Q, (-(q_frac / s) * (degZ G'' i * dbar)) ^ 2) =
        (q_frac / Real.sqrt (q_frac * r_frac)) * Real.sqrt V_Q * dbar := by
      have h1 : ∑ i ∈ Q, (-(q_frac / s) * (degZ G'' i * dbar)) ^ 2 =
          (q_frac / s * dbar) ^ 2 * ((m'' : ℝ) * V_Q) := by
        have ht : ∀ i ∈ Q, (-(q_frac / s) * (degZ G'' i * dbar)) ^ 2 =
            (q_frac / s * dbar) ^ 2 * (degZ G'' i) ^ 2 := fun _ _ => by ring
        rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
        have hsum_Z2 : ∑ i ∈ Q, (degZ G'' i) ^ 2 = (m'' : ℝ) * V_Q := by
          rw [hVQ_def]; field_simp [hm_pos.ne']
        rw [hsum_Z2]
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hm_pos.le, hs_eq]
      field_simp [(Real.sqrt_pos.mpr hqr_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne']
    rw [hpart1, hpart2] at htri
    have hmul := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hXQ_le (Real.sqrt_pos.mpr hqr_pos).le) hdbar_pos.le
    have hsq_rad : Real.sqrt (40 / 39 : ℝ) * q_frac * Real.sqrt c_1 / Real.sqrt (q_frac * r_frac) =
        Real.sqrt ((40 / 39 : ℝ) * (q_frac / r_frac) * c_1) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (40 / 39 : ℝ) * (q_frac / r_frac)),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 40 / 39),
          Real.sqrt_div hq_pos.le, Real.sqrt_mul hq_pos.le]
      field_simp [(Real.sqrt_pos.mpr hq_pos).ne', (Real.sqrt_pos.mpr hr_pos).ne']
      ring_nf; rw [Real.sq_sqrt hq_pos.le]
    have hcomb : (Real.sqrt V_Q + Real.sqrt (40 / 39 : ℝ) * q_frac * Real.sqrt c_1) /
        Real.sqrt (q_frac * r_frac) * dbar +
        q_frac / Real.sqrt (q_frac * r_frac) * Real.sqrt V_Q * dbar =
        (Real.sqrt ((40 / 39 : ℝ) * (q_frac / r_frac) * c_1) +
          ((1 + q_frac) / Real.sqrt (q_frac * r_frac)) * Real.sqrt V_Q) * dbar := by
      rw [add_div, hsq_rad]; ring
    linarith only [htri, hmul, hcomb]
  have hsq_norm := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_vQ 2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), mul_pow] at hsq_norm
  set u_t : ℝ := Real.sqrt ((40 / 39 : ℝ) * (q_frac / r_frac) * c_1)
  set w_t : ℝ := ((1 + q_frac) / Real.sqrt (q_frac * r_frac)) * Real.sqrt V_Q
  have hamgm : (u_t + w_t) ^ 2 ≤ 26 * u_t ^ 2 + 1.04 * w_t ^ 2 := by
    nlinarith only [sq_nonneg (5 * u_t - (1 / 5 : ℝ) * w_t)]
  have hu_sq : u_t ^ 2 = (40 / 39 : ℝ) * (q_frac / r_frac) * c_1 := Real.sq_sqrt (by positivity)
  have hw_sq : w_t ^ 2 = ((1 + q_frac) ^ 2 / (q_frac * r_frac)) * V_Q := by
    dsimp [w_t]; rw [mul_pow, div_pow, Real.sq_sqrt hqr_pos.le, Real.sq_sqrt hVQ_nonneg]
  have h1 := mul_le_mul_of_nonneg_right hamgm (sq_nonneg dbar)
  rw [hu_sq, hw_sq] at h1
  linarith only [hsq_norm, h1]

/-- **Lemma 3.5 (`Lemma G2.4` — 6-Line Paired-Box Cut-Vector `CenteredSpectralCap` Bound):**
For `m'' ≥ 40`, partition `A' ⊔ B' = Finset.univ` with `γ = |A'|/m'' ∈ [1/3, 2/3]`,
`d(A'), d(B') < c_1 p''` (`c_1 ∈ (0, 0.001]`), `degVar G'' ≤ V`, and `yᵀ A y ≤ Λ_box ‖y‖²`
on `H''^⊥` (`Λ_box ≥ 0`), unconditionally deduces:
`CenteredSpectralCap (adjMat G'') (Λ_box + (67.4 * c_1 + 13.14 * V) * dbar'')`. -/
theorem lemma_g2_4_cut_vector_cap {m'' : ℕ} (hm : 40 ≤ m'')
    (G'' : SimpleGraph (Fin m'')) [DecidableRel G''.Adj]
    (A' B' : Finset (Fin m''))
    (hdisj : Disjoint A' B') (hunion : A' ∪ B' = Finset.univ)
    (hγ_lo : (1 / 3 : ℝ) ≤ (A'.card : ℝ) / (m'' : ℝ))
    (hγ_hi : (A'.card : ℝ) / (m'' : ℝ) ≤ 2 / 3)
    {c_1 V Λ_box : ℝ} (hc1_pos : 0 < c_1) (hc1_le : c_1 ≤ 0.001)
    (hV0 : 0 ≤ V) (hΛ0 : 0 ≤ Λ_box)
    (hp''_pos : 0 < combDensity G'' Finset.univ)
    (hdA : combDensity G'' A' < c_1 * combDensity G'' Finset.univ)
    (hdB : combDensity G'' B' < c_1 * combDensity G'' Finset.univ)
    (hvar : degVar G'' ≤ V)
    (hbox : ∀ y : Fin m'' → ℝ,
      (∑ i ∈ A', y i) = 0 → (∑ i ∈ B', y i) = 0 →
      quadForm (adjMat G'') y ≤ Λ_box * ∑ i : Fin m'', (y i) ^ 2) :
    CenteredSpectralCap (adjMat G'')
      (Λ_box + (67.4 * c_1 + 13.14 * V) * (((m'' : ℝ) - 1) * combDensity G'' Finset.univ)) := by
  classical
  have hm_r : (40 : ℝ) ≤ (m'' : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m'' : ℝ) := by linarith only [hm_r]
  set p'' : ℝ := combDensity G'' Finset.univ
  set dbar : ℝ := ((m'' : ℝ) - 1) * p''
  have hdbar_pos : 0 < dbar := mul_pos (by linarith only [hm_r]) hp''_pos
  set γ : ℝ := (A'.card : ℝ) / (m'' : ℝ)
  have hcard_sum : A'.card + B'.card = m'' := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hA_eq : (A'.card : ℝ) = γ * (m'' : ℝ) := by dsimp [γ]; field_simp [hm_pos.ne']
  have hB_eq : (B'.card : ℝ) = (1 - γ) * (m'' : ℝ) := by
    have : (A'.card : ℝ) + (B'.card : ℝ) = (m'' : ℝ) := by exact_mod_cast hcard_sum
    linarith only [this, hA_eq]
  have hγ_pos : 0 < γ := by linarith only [hγ_lo]
  have h1γ_pos : 0 < 1 - γ := by linarith only [hγ_hi]
  have hγ1γ_pos : 0 < γ * (1 - γ) := mul_pos hγ_pos h1γ_pos
  have hA_ge2 : 2 ≤ A'.card := by exact_mod_cast (by nlinarith only [hA_eq, hγ_lo, hm_r] : (2 : ℝ) ≤ (A'.card : ℝ))
  have hB_ge2 : 2 ≤ B'.card := by exact_mod_cast (by nlinarith only [hB_eq, hγ_hi, hm_r] : (2 : ℝ) ≤ (B'.card : ℝ))
  have hsum_AB : ∀ f : Fin m'' → ℝ, (∑ i : Fin m'', f i) = (∑ i ∈ A', f i) + ∑ i ∈ B', f i := by
    intro f; rw [← Finset.sum_union hdisj, hunion]
  have hmem_notA : ∀ i : Fin m'', i ∉ A' ↔ i ∈ B' := by
    intro i; constructor
    · intro h; exact (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i)).resolve_left h
    · intro h; exact Finset.disjoint_right.mp hdisj h
  set s : ℝ := Real.sqrt (γ * (1 - γ) * (m'' : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hγ1γ_pos hm_pos)
  have hs_sq : s ^ 2 = γ * (1 - γ) * (m'' : ℝ) := Real.sq_sqrt (mul_pos hγ1γ_pos hm_pos).le
  let z : Fin m'' → ℝ := fun i => if i ∈ A' then (1 - γ) / s else -γ / s
  have hz_norm : ∑ i : Fin m'', (z i) ^ 2 = 1 := by
    rw [hsum_AB]
    have h1 : ∑ i ∈ A', (z i) ^ 2 = (A'.card : ℝ) * ((1 - γ) / s) ^ 2 := by
      have : ∀ i ∈ A', (z i) ^ 2 = ((1 - γ) / s) ^ 2 := fun i hi => by simp [z, hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ B', (z i) ^ 2 = (B'.card : ℝ) * (-γ / s) ^ 2 := by
      have : ∀ i ∈ B', (z i) ^ 2 = (-γ / s) ^ 2 := fun i hi => by simp [z, (hmem_notA i).mpr hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, hA_eq, hB_eq, div_pow, div_pow, hs_sq]
    field_simp [hγ_pos.ne', h1γ_pos.ne', hm_pos.ne']; ring
  have hde_U : (doubleEdgeCount G'' Finset.univ : ℝ) = (m'' : ℝ) * dbar := by
    dsimp [dbar, p'']; unfold combDensity; rw [Finset.card_univ, Fintype.card_fin]
    field_simp [hm_pos.ne', (by linarith only [hm_r] : (m'' : ℝ) - 1 ≠ 0)]
  have hde_A : (doubleEdgeCount G'' A' : ℝ) < (40 / 39 : ℝ) * γ ^ 2 * c_1 * (m'' : ℝ) * dbar := by
    have hA_den : 0 < (A'.card : ℝ) * ((A'.card : ℝ) - 1) := by
      have h2r : (2 : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast hA_ge2
      nlinarith only [h2r]
    have h1 : (doubleEdgeCount G'' A' : ℝ) < c_1 * p'' * ((A'.card : ℝ) * ((A'.card : ℝ) - 1)) := by
      unfold combDensity at hdA; exact (div_lt_iff₀ hA_den).mp hdA
    have h2 : (A'.card : ℝ) * ((A'.card : ℝ) - 1) ≤ (A'.card : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (A'.card : ℝ) := Nat.cast_nonneg A'.card
      nlinarith only [h0]
    have h3 : c_1 * p'' * (A'.card : ℝ) ^ 2 ≤ (40 / 39 : ℝ) * γ ^ 2 * c_1 * (m'' : ℝ) * dbar := by
      rw [hA_eq]; dsimp [dbar]
      have h4039 : (m'' : ℝ) ≤ (40 / 39 : ℝ) * ((m'' : ℝ) - 1) := by linarith only [hm_r]
      have hmul := mul_le_mul_of_nonneg_left h4039
        (mul_nonneg (mul_nonneg (mul_nonneg hc1_pos.le hp''_pos.le) (sq_nonneg γ)) hm_pos.le)
      have hl : c_1 * p'' * (γ * (m'' : ℝ)) ^ 2 = c_1 * p'' * γ ^ 2 * (m'' : ℝ) * (m'' : ℝ) := by ring
      have hr : c_1 * p'' * γ ^ 2 * (m'' : ℝ) * ((40 / 39 : ℝ) * ((m'' : ℝ) - 1)) =
          (40 / 39 : ℝ) * γ ^ 2 * c_1 * (m'' : ℝ) * (((m'' : ℝ) - 1) * p'') := by ring
      linarith only [hmul, hl, hr]
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc1_pos.le hp''_pos.le)
    linarith only [h1, h3, h4]
  have hde_B : (doubleEdgeCount G'' B' : ℝ) < (40 / 39 : ℝ) * (1 - γ) ^ 2 * c_1 * (m'' : ℝ) * dbar := by
    have hB_den : 0 < (B'.card : ℝ) * ((B'.card : ℝ) - 1) := by
      have h2r : (2 : ℝ) ≤ (B'.card : ℝ) := by exact_mod_cast hB_ge2
      nlinarith only [h2r]
    have h1 : (doubleEdgeCount G'' B' : ℝ) < c_1 * p'' * ((B'.card : ℝ) * ((B'.card : ℝ) - 1)) := by
      unfold combDensity at hdB; exact (div_lt_iff₀ hB_den).mp hdB
    have h2 : (B'.card : ℝ) * ((B'.card : ℝ) - 1) ≤ (B'.card : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (B'.card : ℝ) := Nat.cast_nonneg B'.card
      nlinarith only [h0]
    have h3 : c_1 * p'' * (B'.card : ℝ) ^ 2 ≤ (40 / 39 : ℝ) * (1 - γ) ^ 2 * c_1 * (m'' : ℝ) * dbar := by
      rw [hB_eq]; dsimp [dbar]
      have h4039 : (m'' : ℝ) ≤ (40 / 39 : ℝ) * ((m'' : ℝ) - 1) := by linarith only [hm_r]
      have hmul := mul_le_mul_of_nonneg_left h4039
        (mul_nonneg (mul_nonneg (mul_nonneg hc1_pos.le hp''_pos.le) (sq_nonneg (1 - γ))) hm_pos.le)
      have hl : c_1 * p'' * ((1 - γ) * (m'' : ℝ)) ^ 2 = c_1 * p'' * (1 - γ) ^ 2 * (m'' : ℝ) * (m'' : ℝ) := by ring
      have hr : c_1 * p'' * (1 - γ) ^ 2 * (m'' : ℝ) * ((40 / 39 : ℝ) * ((m'' : ℝ) - 1)) =
          (40 / 39 : ℝ) * (1 - γ) ^ 2 * c_1 * (m'' : ℝ) * (((m'' : ℝ) - 1) * p'') := by ring
      linarith only [hmul, hl, hr]
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc1_pos.le hp''_pos.le)
    linarith only [h1, h3, h4]
  set Δ_z : ℝ := 1 - (40 / 39 : ℝ) * c_1
  have hΔz_gt : (0.998 : ℝ) < Δ_z := by dsimp [Δ_z]; linarith only [hc1_le]
  have hz_quad : quadForm (adjMat G'') z ≤ -Δ_z * dbar := by
    have hde_split : (doubleEdgeCount G'' Finset.univ : ℝ) =
        (doubleEdgeCount G'' A' : ℝ) + (doubleEdgeCount G'' B' : ℝ) +
        2 * ∑ i ∈ A', ∑ j ∈ B', adjMat G'' i j := by
      rw [doubleEdgeCount_cast_eq_sum_adjMat, doubleEdgeCount_cast_eq_sum_adjMat,
          doubleEdgeCount_cast_eq_sum_adjMat, ← hunion, Finset.sum_union hdisj]
      simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
      have hsym : ∑ i ∈ B', ∑ j ∈ A', adjMat G'' i j = ∑ i ∈ A', ∑ j ∈ B', adjMat G'' i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => adjMat_symm G'' j i))
      linarith only [hsym]
    have hz_id : quadForm (adjMat G'') z =
        (doubleEdgeCount G'' A' : ℝ) / (γ * (m'' : ℝ)) +
        (doubleEdgeCount G'' B' : ℝ) / ((1 - γ) * (m'' : ℝ)) -
        (doubleEdgeCount G'' Finset.univ : ℝ) / (m'' : ℝ) := by
      unfold quadForm; rw [hsum_AB]
      have hAA : ∑ i ∈ A', ∑ j ∈ A', z i * adjMat G'' i j * z j =
          ((1 - γ) / s) ^ 2 * (doubleEdgeCount G'' A' : ℝ) := by
        rw [doubleEdgeCount_cast_eq_sum_adjMat, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j hj => by simp [z, hi, hj]; ring)
      have hBB : ∑ i ∈ B', ∑ j ∈ B', z i * adjMat G'' i j * z j =
          (-γ / s) ^ 2 * (doubleEdgeCount G'' B' : ℝ) := by
        rw [doubleEdgeCount_cast_eq_sum_adjMat, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j hj => by
          simp [z, (hmem_notA i).mpr hi, (hmem_notA j).mpr hj]; ring)
      have hAB : ∑ i ∈ A', ∑ j ∈ B', z i * adjMat G'' i j * z j =
          ((1 - γ) / s) * (-γ / s) * ∑ i ∈ A', ∑ j ∈ B', adjMat G'' i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j hj => by
          simp [z, hi, (hmem_notA j).mpr hj]; ring)
      have hBA : ∑ i ∈ B', ∑ j ∈ A', z i * adjMat G'' i j * z j =
          ((1 - γ) / s) * (-γ / s) * ∑ i ∈ A', ∑ j ∈ B', adjMat G'' i j := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j hj => by
          simp [z, hi, (hmem_notA j).mpr hj, adjMat_symm G'' j i]; ring)
      have hsplit_inner : (∑ i ∈ A', ∑ j : Fin m'', z i * adjMat G'' i j * z j) +
          (∑ i ∈ B', ∑ j : Fin m'', z i * adjMat G'' i j * z j) =
          ((1 - γ) / s) ^ 2 * (doubleEdgeCount G'' A' : ℝ) +
          (-γ / s) ^ 2 * (doubleEdgeCount G'' B' : ℝ) +
          2 * (((1 - γ) / s) * (-γ / s) * ∑ i ∈ A', ∑ j ∈ B', adjMat G'' i j) := by
        have ha : ∑ i ∈ A', ∑ j : Fin m'', z i * adjMat G'' i j * z j =
            (∑ i ∈ A', ∑ j ∈ A', z i * adjMat G'' i j * z j) +
            (∑ i ∈ A', ∑ j ∈ B', z i * adjMat G'' i j * z j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => hsum_AB _)
        have hb : ∑ i ∈ B', ∑ j : Fin m'', z i * adjMat G'' i j * z j =
            (∑ i ∈ B', ∑ j ∈ A', z i * adjMat G'' i j * z j) +
            (∑ i ∈ B', ∑ j ∈ B', z i * adjMat G'' i j * z j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => hsum_AB _)
        rw [ha, hb, hAA, hBB, hAB, hBA]; ring
      rw [hsplit_inner]
      have hcross : 2 * ∑ i ∈ A', ∑ j ∈ B', adjMat G'' i j =
          (doubleEdgeCount G'' Finset.univ : ℝ) - (doubleEdgeCount G'' A' : ℝ) -
          (doubleEdgeCount G'' B' : ℝ) := by linarith only [hde_split]
      calc ((1 - γ) / s) ^ 2 * (doubleEdgeCount G'' A' : ℝ) +
            (-γ / s) ^ 2 * (doubleEdgeCount G'' B' : ℝ) +
            2 * (((1 - γ) / s) * (-γ / s) * ∑ i ∈ A', ∑ j ∈ B', adjMat G'' i j)
          = ((1 - γ) ^ 2 * (doubleEdgeCount G'' A' : ℝ) + γ ^ 2 * (doubleEdgeCount G'' B' : ℝ) -
              γ * (1 - γ) * (2 * ∑ i ∈ A', ∑ j ∈ B', adjMat G'' i j)) / s ^ 2 := by
            field_simp [hs_pos.ne']; ring
        _ = ((1 - γ) * (doubleEdgeCount G'' A' : ℝ) + γ * (doubleEdgeCount G'' B' : ℝ) -
              γ * (1 - γ) * (doubleEdgeCount G'' Finset.univ : ℝ)) / (γ * (1 - γ) * (m'' : ℝ)) := by
            rw [hcross, hs_sq]; ring
        _ = _ := by field_simp [hγ_pos.ne', h1γ_pos.ne', hm_pos.ne']
    rw [hz_id, hde_U, mul_div_cancel_left₀ _ hm_pos.ne']
    have hA_term : (doubleEdgeCount G'' A' : ℝ) / (γ * (m'' : ℝ)) < (40 / 39 : ℝ) * γ * c_1 * dbar := by
      rw [div_lt_iff₀ (mul_pos hγ_pos hm_pos)]
      have heq : (40 / 39 : ℝ) * γ * c_1 * dbar * (γ * (m'' : ℝ)) =
          (40 / 39 : ℝ) * γ ^ 2 * c_1 * (m'' : ℝ) * dbar := by ring
      linarith only [hde_A, heq]
    have hB_term : (doubleEdgeCount G'' B' : ℝ) / ((1 - γ) * (m'' : ℝ)) < (40 / 39 : ℝ) * (1 - γ) * c_1 * dbar := by
      rw [div_lt_iff₀ (mul_pos h1γ_pos hm_pos)]
      have heq : (40 / 39 : ℝ) * (1 - γ) * c_1 * dbar * ((1 - γ) * (m'' : ℝ)) =
          (40 / 39 : ℝ) * (1 - γ) ^ 2 * c_1 * (m'' : ℝ) * dbar := by ring
      linarith only [hde_B, heq]
    have hsum_coef : (40 / 39 : ℝ) * γ * c_1 * dbar + (40 / 39 : ℝ) * (1 - γ) * c_1 * dbar - dbar = -Δ_z * dbar := by
      dsimp [Δ_z]; ring
    linarith only [hA_term, hB_term, hsum_coef]
  let v_shift : Fin m'' → ℝ := fun i =>
    if i ∈ A' then matVec (adjMat G'') z i + (γ / s) * dbar
    else matVec (adjMat G'') z i - ((1 - γ) / s) * dbar
  set V_A : ℝ := (∑ i ∈ A', (degZ G'' i) ^ 2) / (m'' : ℝ)
  set V_B : ℝ := (∑ i ∈ B', (degZ G'' i) ^ 2) / (m'' : ℝ)
  have hVA_nonneg : 0 ≤ V_A := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hm_pos.le
  have hVB_nonneg : 0 ≤ V_B := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hm_pos.le
  have hV_sum : V_A + V_B ≤ V := by
    have h1 : V_A + V_B = degVar G'' := by dsimp [V_A, V_B, degVar]; rw [← add_div, ← hsum_AB]
    linarith only [h1, hvar]
  have hmv_common : ∀ i : Fin m'',
      matVec (adjMat G'') z i =
        ((1 - γ) / s) * (degIn G'' A' i : ℝ) + (-γ / s) * (degIn G'' B' i : ℝ) := by
    intro i; unfold matVec; rw [hsum_AB]
    have h1 : ∑ j ∈ A', adjMat G'' i j * z j = ((1 - γ) / s) * (degIn G'' A' i : ℝ) := by
      have ht : ∀ j ∈ A', adjMat G'' i j * z j = ((1 - γ) / s) * (if G''.Adj i j then 1 else 0) :=
        fun j hj => by simp only [z, hj, ↓reduceIte, adjMat]; ring
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]; congr 1; unfold degIn; rw [Finset.sum_boole]
    have h2 : ∑ j ∈ B', adjMat G'' i j * z j = (-γ / s) * (degIn G'' B' i : ℝ) := by
      have ht : ∀ j ∈ B', adjMat G'' i j * z j = (-γ / s) * (if G''.Adj i j then 1 else 0) :=
        fun j hj => by simp only [z, (hmem_notA j).mpr hj, ↓reduceIte, adjMat]; ring
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]; congr 1; unfold degIn; rw [Finset.sum_boole]
    rw [h1, h2]
  have hdeg_sum_all : ∀ i : Fin m'',
      (degIn G'' A' i : ℝ) + (degIn G'' B' i : ℝ) = (degIn G'' Finset.univ i : ℝ) := by
    intro i
    have hnat : degIn G'' A' i + degIn G'' B' i = degIn G'' Finset.univ i := by
      unfold degIn; rw [← Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj),
        ← Finset.filter_union, hunion]
    exact_mod_cast hnat
  have hdegZ_all : ∀ i : Fin m'', degZ G'' i * dbar = (degIn G'' Finset.univ i : ℝ) - dbar := by
    intro i; unfold degZ; change ((degIn G'' Finset.univ i : ℝ) / dbar - 1) * dbar = _
    field_simp [hdbar_pos.ne']
  have hblock_vA : ∑ i ∈ A', (v_shift i) ^ 2 ≤
      (26 * (40 / 39 : ℝ) * (γ / (1 - γ)) * c_1 + 1.04 * ((1 + γ) ^ 2 / (γ * (1 - γ))) * V_A) * dbar ^ 2 := by
    have heq : ∑ i ∈ A', (v_shift i) ^ 2 =
        ∑ i ∈ A', ((degIn G'' A' i : ℝ) / s - (γ / s) * (degZ G'' i * dbar)) ^ 2 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [v_shift, hi, ↓reduceIte]; rw [hmv_common i, hdegZ_all i, ← hdeg_sum_all i]; ring
    rw [heq]
    exact g2_4_block_norm_sq G'' A' hm_pos hdbar_pos hc1_pos hγ_pos h1γ_pos hs_pos hs_sq rfl rfl hde_A
  have hblock_vB : ∑ i ∈ B', (v_shift i) ^ 2 ≤
      (26 * (40 / 39 : ℝ) * ((1 - γ) / γ) * c_1 + 1.04 * ((2 - γ) ^ 2 / (γ * (1 - γ))) * V_B) * dbar ^ 2 := by
    have heq : ∑ i ∈ B', (v_shift i) ^ 2 =
        ∑ i ∈ B', ((degIn G'' B' i : ℝ) / s - ((1 - γ) / s) * (degZ G'' i * dbar)) ^ 2 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [v_shift, (hmem_notA i).mpr hi, ↓reduceIte]; rw [hmv_common i, hdegZ_all i, ← hdeg_sum_all i]; ring
    rw [heq]
    have hraw := g2_4_block_norm_sq G'' B' hm_pos hdbar_pos hc1_pos h1γ_pos hγ_pos hs_pos
      (by rw [hs_sq]; ring) rfl rfl hde_B
    have h2g : 1 + (1 - γ) = 2 - γ := by ring
    have hmulc : (1 - γ) * γ = γ * (1 - γ) := by ring
    rwa [h2g, hmulc] at hraw
  set Bsq : ℝ := ∑ i : Fin m'', (v_shift i) ^ 2
  have hBsq_le : Bsq ≤ ((200 / 3 : ℝ) * c_1 + 13 * V) * dbar ^ 2 := by
    dsimp [Bsq]; rw [hsum_AB]
    have hγ_sum : γ / (1 - γ) + (1 - γ) / γ ≤ 5 / 2 := by
      have h1 : γ / (1 - γ) + (1 - γ) / γ = (γ ^ 2 + (1 - γ) ^ 2) / (γ * (1 - γ)) := by
        field_simp [hγ_pos.ne', h1γ_pos.ne']
      rw [h1, div_le_iff₀ hγ1γ_pos]
      nlinarith only [hγ_lo, hγ_hi]
    have hγ_v1 : (1 + γ) ^ 2 / (γ * (1 - γ)) ≤ 12.5 := by
      rw [div_le_iff₀ hγ1γ_pos]; nlinarith only [hγ_lo, hγ_hi]
    have hγ_v2 : (2 - γ) ^ 2 / (γ * (1 - γ)) ≤ 12.5 := by
      rw [div_le_iff₀ hγ1γ_pos]; nlinarith only [hγ_lo, hγ_hi]
    have h1 : 26 * (40 / 39 : ℝ) * (γ / (1 - γ)) * c_1 + 26 * (40 / 39 : ℝ) * ((1 - γ) / γ) * c_1 ≤
        (200 / 3 : ℝ) * c_1 := by
      have := mul_le_mul_of_nonneg_right hγ_sum (by positivity : 0 ≤ 26 * (40 / 39 : ℝ) * c_1)
      linarith only [this]
    have h2 : 1.04 * ((1 + γ) ^ 2 / (γ * (1 - γ))) * V_A +
        1.04 * ((2 - γ) ^ 2 / (γ * (1 - γ))) * V_B ≤ 13 * V := by
      have ha := mul_le_mul_of_nonneg_right hγ_v1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.04) hVA_nonneg)
      have hb := mul_le_mul_of_nonneg_right hγ_v2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.04) hVB_nonneg)
      linarith only [ha, hb, hV_sum]
    have htot := add_le_add hblock_vA hblock_vB
    have hmul := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (sq_nonneg dbar)
    linarith only [htot, hmul]
  refine ⟨by positivity, fun x hx_sum => ?_⟩
  set α : ℝ := ∑ i : Fin m'', z i * x i
  let w : Fin m'' → ℝ := fun i => x i - α * z i
  have hwA : ∑ i ∈ A', w i = 0 := by
    have hsumA_x : ∑ i ∈ A', x i = -(∑ i ∈ B', x i) := by rw [hsum_AB] at hx_sum; linarith only [hx_sum]
    have hα_eq : α = (∑ i ∈ A', x i) / s := by
      dsimp [α]; rw [hsum_AB]
      have h1 : ∑ i ∈ A', z i * x i = ((1 - γ) / s) * ∑ i ∈ A', x i := by
        have ht : ∀ i ∈ A', z i * x i = ((1 - γ) / s) * x i := fun i hi => by simp [z, hi]
        rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
      have h2 : ∑ i ∈ B', z i * x i = (-γ / s) * ∑ i ∈ B', x i := by
        have ht : ∀ i ∈ B', z i * x i = (-γ / s) * x i := fun i hi => by simp [z, (hmem_notA i).mpr hi]
        rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
      rw [h1, h2, show ∑ i ∈ B', x i = -(∑ i ∈ A', x i) by linarith only [hsumA_x]]; ring
    have hsumA_z : ∑ i ∈ A', z i = γ * (1 - γ) * (m'' : ℝ) / s := by
      have ht : ∀ i ∈ A', z i = (1 - γ) / s := fun i hi => by simp [z, hi]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, hA_eq]; ring
    dsimp [w]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hα_eq, hsumA_z]
    rw [div_mul_div_comm, ← sq, hs_sq]; field_simp [hγ_pos.ne', h1γ_pos.ne', hm_pos.ne']; ring
  have hwB : ∑ i ∈ B', w i = 0 := by
    have hz_sum : ∑ i : Fin m'', z i = 0 := by
      rw [hsum_AB]
      have h1 : ∑ i ∈ A', z i = (A'.card : ℝ) * ((1 - γ) / s) := by
        have ht : ∀ i ∈ A', z i = (1 - γ) / s := fun i hi => by simp [z, hi]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ i ∈ B', z i = (B'.card : ℝ) * (-γ / s) := by
        have ht : ∀ i ∈ B', z i = -γ / s := fun i hi => by simp [z, (hmem_notA i).mpr hi]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      rw [h1, h2, hA_eq, hB_eq]; ring
    have hw_sum : ∑ i : Fin m'', w i = 0 := by
      dsimp [w]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx_sum, hz_sum]; ring
    rw [hsum_AB, hwA, zero_add] at hw_sum; exact hw_sum
  have hnorm_split : α ^ 2 + ∑ i : Fin m'', (w i) ^ 2 = ∑ i : Fin m'', (x i) ^ 2 := by
    have hexp : ∑ i : Fin m'', (w i) ^ 2 =
        (∑ i : Fin m'', (x i) ^ 2) - 2 * α * (∑ i : Fin m'', z i * x i) + α ^ 2 * ∑ i : Fin m'', (z i) ^ 2 := by
      have ht : ∀ i, (w i) ^ 2 = (x i) ^ 2 - 2 * α * (z i * x i) + α ^ 2 * (z i) ^ 2 := fun _ => by dsimp [w]; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hz_norm] at hexp; change _ at hexp; linarith only [hexp]
  have hquad_split : quadForm (adjMat G'') x =
      α ^ 2 * quadForm (adjMat G'') z + 2 * α * (∑ i : Fin m'', v_shift i * w i) +
      quadForm (adjMat G'') w := by
    have hshift_eq : ∑ i : Fin m'', v_shift i * w i = ∑ i : Fin m'', matVec (adjMat G'') z i * w i := by
      rw [hsum_AB, hsum_AB]
      have h1 : ∑ i ∈ A', v_shift i * w i = ∑ i ∈ A', matVec (adjMat G'') z i * w i := by
        have ht : ∀ i ∈ A', v_shift i * w i = matVec (adjMat G'') z i * w i + ((γ / s) * dbar) * w i :=
          fun i hi => by simp only [v_shift, hi, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, hwA, mul_zero, add_zero]
      have h2 : ∑ i ∈ B', v_shift i * w i = ∑ i ∈ B', matVec (adjMat G'') z i * w i := by
        have ht : ∀ i ∈ B', v_shift i * w i = matVec (adjMat G'') z i * w i - (((1 - γ) / s) * dbar) * w i :=
          fun i hi => by simp only [v_shift, (hmem_notA i).mpr hi, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hwB, mul_zero, sub_zero]
      rw [h1, h2]
    rw [hshift_eq]
    have hx_eq : ∀ i, x i = α * z i + w i := fun i => by dsimp [w]; ring
    unfold quadForm matVec
    have hterm : ∀ i j : Fin m'', x i * adjMat G'' i j * x j =
        α ^ 2 * (z i * adjMat G'' i j * z j) +
        α * (adjMat G'' i j * z j * w i) +
        α * (adjMat G'' j i * z i * w j) +
        w i * adjMat G'' i j * w j := by
      intro i j; rw [hx_eq i, hx_eq j, adjMat_symm G'' j i]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcross1 : ∑ i : Fin m'', ∑ j : Fin m'', adjMat G'' i j * z j * w i =
        ∑ i : Fin m'', (∑ j : Fin m'', adjMat G'' i j * z j) * w i :=
      Finset.sum_congr rfl (fun _ _ => (Finset.sum_mul _ _ _).symm)
    have hcross2 : ∑ i : Fin m'', ∑ j : Fin m'', adjMat G'' j i * z i * w j =
        ∑ i : Fin m'', (∑ j : Fin m'', adjMat G'' i j * z j) * w i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => (Finset.sum_mul _ _ _).symm)
    rw [hcross1, hcross2]; ring
  have hcross_cs : 2 * α * (∑ i : Fin m'', v_shift i * w i) ≤
      (Δ_z * dbar + Λ_box) * α ^ 2 + (Bsq / (Δ_z * dbar + Λ_box)) * ∑ i : Fin m'', (w i) ^ 2 := by
    have hD_pos : 0 < Δ_z * dbar + Λ_box := by nlinarith only [hΔz_gt, hdbar_pos, hΛ0]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v_shift w
    have hsq_nonneg : 0 ≤ (Real.sqrt (Δ_z * dbar + Λ_box) * α -
        (∑ i : Fin m'', v_shift i * w i) / Real.sqrt (Δ_z * dbar + Λ_box)) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt (Δ_z * dbar + Λ_box) * α -
        (∑ i : Fin m'', v_shift i * w i) / Real.sqrt (Δ_z * dbar + Λ_box)) ^ 2 =
        (Δ_z * dbar + Λ_box) * α ^ 2 - 2 * α * (∑ i : Fin m'', v_shift i * w i) +
        (∑ i : Fin m'', v_shift i * w i) ^ 2 / (Δ_z * dbar + Λ_box) := by
      have hne : Real.sqrt (Δ_z * dbar + Λ_box) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
      rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hD_pos.le]
      field_simp [hne]
    have hdiv_le : (∑ i : Fin m'', v_shift i * w i) ^ 2 / (Δ_z * dbar + Λ_box) ≤
        (Bsq / (Δ_z * dbar + Λ_box)) * ∑ i : Fin m'', (w i) ^ 2 := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hcs hD_pos.le
    linarith only [hsq_nonneg, hexp, hdiv_le]
  have hw_box := hbox w hwA hwB
  have hBsq_nonneg : 0 ≤ Bsq := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hBsq_div : Bsq / (Δ_z * dbar + Λ_box) ≤ (67.4 * c_1 + 13.14 * V) * dbar := by
    have h1 : Bsq / (Δ_z * dbar + Λ_box) ≤ Bsq / (Δ_z * dbar) :=
      div_le_div_of_nonneg_left hBsq_nonneg
        (mul_pos (by linarith only [hΔz_gt]) hdbar_pos) (by linarith only [hΛ0])
    have h2 : Bsq / (Δ_z * dbar) ≤ (((200 / 3 : ℝ) * c_1 + 13 * V) / Δ_z) * dbar := by
      have hdiv := div_le_div_of_nonneg_right hBsq_le (mul_pos (show 0 < Δ_z by linarith only [hΔz_gt]) hdbar_pos).le
      have hrhs : (((200 / 3 : ℝ) * c_1 + 13 * V) * dbar ^ 2) / (Δ_z * dbar) =
          (((200 / 3 : ℝ) * c_1 + 13 * V) / Δ_z) * dbar := by
        field_simp [(by linarith only [hΔz_gt] : 0 < Δ_z).ne', hdbar_pos.ne']
      linarith only [hdiv, hrhs]
    have h3 : ((200 / 3 : ℝ) * c_1 + 13 * V) / Δ_z ≤ 67.4 * c_1 + 13.14 * V := by
      rw [div_le_iff₀ (by linarith only [hΔz_gt])]; nlinarith only [hΔz_gt, hc1_pos, hV0]
    have h4 := mul_le_mul_of_nonneg_right h3 hdbar_pos.le
    linarith only [h1, h2, h4]
  have hw_le_x : ∑ i : Fin m'', (w i) ^ 2 ≤ ∑ i : Fin m'', (x i) ^ 2 := by
    nlinarith only [hnorm_split, sq_nonneg α]
  have h1 : α ^ 2 * quadForm (adjMat G'') z ≤ α ^ 2 * (-Δ_z * dbar) :=
    mul_le_mul_of_nonneg_left hz_quad (sq_nonneg α)
  have h2 : (Bsq / (Δ_z * dbar + Λ_box)) * ∑ i : Fin m'', (w i) ^ 2 ≤
      ((67.4 * c_1 + 13.14 * V) * dbar) * ∑ i : Fin m'', (x i) ^ 2 :=
    mul_le_mul hBsq_div hw_le_x (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have hΛ_eq : Λ_box * α ^ 2 + Λ_box * ∑ i : Fin m'', (w i) ^ 2 = Λ_box * ∑ i : Fin m'', (x i) ^ 2 := by
    rw [← mul_add, hnorm_split]
  have hcomb_eq : α ^ 2 * (-Δ_z * dbar) + (Δ_z * dbar + Λ_box) * α ^ 2 = Λ_box * α ^ 2 := by ring
  have hrhs_eq : Λ_box * ∑ i : Fin m'', (x i) ^ 2 + ((67.4 * c_1 + 13.14 * V) * dbar) * ∑ i : Fin m'', (x i) ^ 2 =
      (Λ_box + (67.4 * c_1 + 13.14 * V) * dbar) * ∑ i : Fin m'', (x i) ^ 2 := by ring
  rw [hquad_split]
  linarith only [h1, hcross_cs, hw_box, h2, hΛ_eq, hcomb_eq, hrhs_eq]

end Gate2_Lemmas

/-! ## Section 5: Theorem 3(2A) Primary Synergy (`Gate 2 × Gate 3`) & Theorem 3(2B) Standalone -/

section Theorem3_2_Gate2

/-- Shared Steps 1–3 of Gate 2 (`PROOFS_M1_SPEC_UNIFIED.md` §§4.2):
from `EigenvalueLe (adjMat G) r Λ`, `d(G) ≥ p > 0`, `p^20 n ≥ 500`, `L ≥ 1`, and `E_2 ≥ 50`,
extracts `G'' = G[U']` on `m'' ≥ (1 / (10 L^{2r} 8^{E_2})) p^{E_2 + 1} n` vertices partitioned as
`A' ⊔ B' = univ`, obeying `(AC)` at `E_2`, `H''^⊥` cap on `G''`, single-box `CenteredSpectralCap`
on every `T ⊆ A'` or `T ⊆ B'`, and lifting back into `G` preserving `IsNearlyRegular`,
`HasPosMinDeg`, and cardinality. -/
theorem gate2_steps_1_to_3 {n r L : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hL : 1 ≤ L)
    {p Λ E_2 : ℝ} (hp0 : 0 < p) (hΛ0 : 0 ≤ Λ) (hE2 : 50 ≤ E_2)
    (hlam : EigenvalueLe (adjMat G) r Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm20 : (500 : ℝ) ≤ p ^ (20 : ℝ) * (n : ℝ)) :
    ∃ (m'' : ℕ) (G'' : SimpleGraph (Fin m'')) (_ : DecidableRel G''.Adj)
      (A' B' : Finset (Fin m''))
      (lift : Finset (Fin m'') → Finset (Fin n)),
      m'' ≤ n ∧
      2 ≤ m'' ∧
      0 < combDensity G'' Finset.univ ∧
      (1 / (10 * ((L : ℝ) ^ r) ^ 2 * (8 : ℝ) ^ E_2)) * p ^ (E_2 + 1) * (n : ℝ) ≤ (m'' : ℝ) ∧
      (1 / (10 * ((L : ℝ) ^ r) ^ 2 * (8 : ℝ) ^ E_2)) * p ^ (E_2 + 1) * (n : ℝ) ≤
        combDensity G'' Finset.univ * (m'' : ℝ) ∧
      HasAllScaleCap G'' Finset.univ E_2 ∧
      Disjoint A' B' ∧
      A' ∪ B' = Finset.univ ∧
      (∀ y : Fin m'' → ℝ, (∑ k ∈ A', y k) = 0 → (∑ k ∈ B', y k) = 0 →
        quadForm (adjMat G'') y ≤
          (Λ + (48 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) *
            combDensity G'' Finset.univ * (m'' : ℝ)) * ∑ k : Fin m'', (y k) ^ 2) ∧
      (∀ T : Finset (Fin m''), (T ⊆ A' ∨ T ⊆ B') →
        CenteredSpectralCap (adjMat (inducedFinGraph G'' T))
          (Λ + (48 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) *
            combDensity G'' Finset.univ * (T.card : ℝ))) ∧
      (∀ R'' : Finset (Fin m''),
        IsNearlyRegular G'' R'' (1 + 0) → True) ∧
      (∀ (ε_lift : ℝ) (R'' : Finset (Fin m'')),
        IsNearlyRegular G'' R'' (1 + ε_lift) →
        HasPosMinDeg G'' R'' →
        IsNearlyRegular G (lift R'') (1 + ε_lift) ∧
        HasPosMinDeg G (lift R'') ∧
        (lift R'').card = R''.card) := by
  classical
  -- Step 1: Adaptive-Scale DI at E_1 = 20
  rcases lemma_p3_2_adaptive_density_increment G hn hp0 (by norm_num : (1 : ℝ) ≤ 20) hdG with
    ⟨U, hU2, hpU, hpot20, hU_lb20, _, _, hacU⟩
  have hU_le_n : U.card ≤ n := by have := Finset.card_le_univ U; rwa [Fintype.card_fin] at this
  have hU_500 : 500 ≤ U.card := by exact_mod_cast (le_trans hm20 hU_lb20)
  let G' := inducedFinGraph G U
  have hlam' : EigenvalueLe (adjMat G') r Λ := eigenvalueLe_inducedFinGraph G r Λ hlam U
  have hp'_eq : combDensity G' Finset.univ = combDensity G U := combDensity_inducedFinGraph G U
  have hp'_ge_p : p ≤ combDensity G' Finset.univ := by rwa [hp'_eq]
  have hp'_pos : 0 < combDensity G' Finset.univ := lt_of_lt_of_le hp0 hp'_ge_p
  have hac' : HasAllScaleCap G' Finset.univ 20 := hasAllScaleCap_inducedFinGraph G hacU
  -- Step 2: Lemma G2.2 Paired-Box Rebalancing
  rcases lemma_g2_2_paired_box_rebalancing hU_500 hr hL G' hΛ0 hp'_pos hac' hlam' with
    ⟨A_box, B_box, hdisj_box, hW2, hW_lb, hW_dens, hbox_cap⟩
  set W' : Finset (Fin U.card) := A_box ∪ B_box
  -- Step 3: Adaptive-Scale DI on G'[W'] at E_2
  rcases lemma_p3_2_adaptive_density_increment_subset G' W' hW2
      (by positivity : 0 < (1 / 8 : ℝ) * combDensity G' Finset.univ)
      (by linarith : 1 ≤ E_2) hW_dens with
    ⟨U', hU'_sub, hU'2, hp''_ge, hpotE2, _, _, _, hacU'⟩
  have hU'_le_U : U'.card ≤ U.card := by have := Finset.card_le_univ U'; rwa [Fintype.card_fin] at this
  let G'' := inducedFinGraph G' U'
  have hp''_eq : combDensity G'' Finset.univ = combDensity G' U' := combDensity_inducedFinGraph G' U'
  have hp''_ge' : (1 / 8 : ℝ) * combDensity G' Finset.univ ≤ combDensity G'' Finset.univ := by
    rwa [hp''_eq]
  have hp''_pos : 0 < combDensity G'' Finset.univ := lt_of_lt_of_le (by positivity) hp''_ge'
  have hp'_le_8p'' : combDensity G' Finset.univ ≤ 8 * combDensity G'' Finset.univ := by linarith
  have hp''_le1 : combDensity G'' Finset.univ ≤ 1 := by
    rw [hp''_eq]; exact combDensity_le_one G' U' hU'2
  -- Potential chain: (p'')^E_2 * |U'| ≥ (1 / (10 L^(2r) 8^E_2)) p^(E_2 + 1) n
  have hpot_final :
      (1 / (10 * ((L : ℝ) ^ r) ^ 2 * (8 : ℝ) ^ E_2)) * p ^ (E_2 + 1) * (n : ℝ) ≤
        (combDensity G'' Finset.univ) ^ E_2 * (U'.card : ℝ) := by
    set p' := combDensity G' Finset.univ
    have h1 : ((1 / 8 : ℝ) * p') ^ E_2 * (p' / (10 * ((L : ℝ) ^ r) ^ 2) * (U.card : ℝ)) ≤
        (combDensity G'' Finset.univ) ^ E_2 * (U'.card : ℝ) := by
      rw [hp''_eq]
      exact le_trans (mul_le_mul_of_nonneg_left hW_lb (Real.rpow_nonneg (by positivity) _)) hpotE2
    have hrew1 : ((1 / 8 : ℝ) * p') ^ E_2 * (p' / (10 * ((L : ℝ) ^ r) ^ 2) * (U.card : ℝ)) =
        (1 / (10 * ((L : ℝ) ^ r) ^ 2 * (8 : ℝ) ^ E_2)) * (p' ^ (E_2 - 19) * (p' ^ (20 : ℝ) * (U.card : ℝ))) := by
      rw [Real.mul_rpow (by norm_num) hp'_pos.le, one_div, Real.inv_rpow (by norm_num)]
      have hpow : p' ^ E_2 * p' = p' ^ (E_2 - 19) * p' ^ (20 : ℝ) := by
        rw [← Real.rpow_add_one hp'_pos.ne', ← Real.rpow_add hp'_pos]; congr 1; ring
      have h8ne : (8 : ℝ) ^ E_2 ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hLne : ((L : ℝ) ^ r) ^ 2 ≠ 0 := by positivity
      calc ((8 : ℝ) ^ E_2)⁻¹ * p' ^ E_2 * (p' / (10 * ((L : ℝ) ^ r) ^ 2) * (U.card : ℝ))
          = (1 / (10 * ((L : ℝ) ^ r) ^ 2 * (8 : ℝ) ^ E_2)) * ((p' ^ E_2 * p') * (U.card : ℝ)) := by
            field_simp [h8ne, hLne]
        _ = (1 / (10 * ((L : ℝ) ^ r) ^ 2 * (8 : ℝ) ^ E_2)) * (p' ^ (E_2 - 19) * (p' ^ (20 : ℝ) * (U.card : ℝ))) := by
            rw [hpow]; ring
    have hpow_mono : p ^ (E_2 - 19) ≤ p' ^ (E_2 - 19) :=
      Real.rpow_le_rpow hp0.le hp'_ge_p (by linarith)
    have hpot20' : p ^ (20 : ℝ) * (n : ℝ) ≤ p' ^ (20 : ℝ) * (U.card : ℝ) := by
      rw [hp'_eq]; exact hpot20
    have hprod_ge : p ^ (E_2 + 1) * (n : ℝ) ≤ p' ^ (E_2 - 19) * (p' ^ (20 : ℝ) * (U.card : ℝ)) := by
      have hmul := mul_le_mul hpow_mono hpot20' (by positivity) (Real.rpow_nonneg hp'_pos.le _)
      have hlhs : p ^ (E_2 - 19) * (p ^ (20 : ℝ) * (n : ℝ)) = p ^ (E_2 + 1) * (n : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hp0]; congr 2; ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left hprod_ge
      (by positivity : 0 ≤ 1 / (10 * ((L : ℝ) ^ r) ^ 2 * (8 : ℝ) ^ E_2))
    linarith
  have hm''_lb : (1 / (10 * ((L : ℝ) ^ r) ^ 2 * (8 : ℝ) ^ E_2)) * p ^ (E_2 + 1) * (n : ℝ) ≤ (U'.card : ℝ) := by
    have hle1 : (combDensity G'' Finset.univ) ^ E_2 ≤ 1 := Real.rpow_le_one hp''_pos.le hp''_le1 (by linarith)
    have h1 := mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg U'.card)
    linarith
  have hm''p''_lb : (1 / (10 * ((L : ℝ) ^ r) ^ 2 * (8 : ℝ) ^ E_2)) * p ^ (E_2 + 1) * (n : ℝ) ≤
      combDensity G'' Finset.univ * (U'.card : ℝ) := by
    have hle : (combDensity G'' Finset.univ) ^ E_2 ≤ combDensity G'' Finset.univ := by
      calc (combDensity G'' Finset.univ) ^ E_2 ≤ (combDensity G'' Finset.univ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hp''_pos hp''_le1 (by linarith)
        _ = combDensity G'' Finset.univ := Real.rpow_one _
    have h1 := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg U'.card)
    linarith
  -- Partition A' ⊔ B' = Finset.univ on Fin U'.card
  let A' : Finset (Fin U'.card) := Finset.univ.filter (fun k : Fin U'.card => embedFin U' k ∈ A_box)
  let B' : Finset (Fin U'.card) := Finset.univ.filter (fun k : Fin U'.card => embedFin U' k ∈ B_box)
  have hdisj' : Disjoint A' B' := by
    rw [Finset.disjoint_left]; intro k hkA hkB
    exact Finset.disjoint_left.mp hdisj_box (Finset.mem_filter.mp hkA).2 (Finset.mem_filter.mp hkB).2
  have hunion' : A' ∪ B' = Finset.univ := by
    ext k; simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_union.mp (hU'_sub (embedFin_mem U' k))
  -- Hereditary H''^⊥ cap on G''
  have hcap_full : ∀ y : Fin U'.card → ℝ, (∑ k ∈ A', y k) = 0 → (∑ k ∈ B', y k) = 0 →
      quadForm (adjMat G'') y ≤
        (Λ + (48 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) *
          combDensity G'' Finset.univ * (U'.card : ℝ)) * ∑ k : Fin U'.card, (y k) ^ 2 := by
    intro y hyA hyB
    have hraw := hbox_cap U' hU'_sub y hyA hyB
    have hcoef : (6 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) * combDensity G' Finset.univ * (U'.card : ℝ) ≤
        (48 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) * combDensity G'' Finset.univ * (U'.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hp'_le_8p''
        (by positivity : 0 ≤ (6 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2))
      have h2 := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg U'.card)
      have heq : (6 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) * (8 * combDensity G'' Finset.univ) * (U'.card : ℝ) =
          (48 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) * combDensity G'' Finset.univ * (U'.card : ℝ) := by ring
      linarith only [h2, heq]
    exact le_trans hraw (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  -- Single-box CenteredSpectralCap on every T ⊆ A' or T ⊆ B' (with T.card factor!)
  have hcap_single : ∀ T : Finset (Fin U'.card), (T ⊆ A' ∨ T ⊆ B') →
      CenteredSpectralCap (adjMat (inducedFinGraph G'' T))
        (Λ + (48 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) *
          combDensity G'' Finset.univ * (T.card : ℝ)) := by
    intro T hT_side
    refine ⟨by positivity, fun y hy_sum => ?_⟩
    set T_U : Finset (Fin U.card) := liftSubset U' T
    have hTU_sub : T_U ⊆ W' := by
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨k, _, rfl⟩
      exact hU'_sub (embedFin_mem U' k)
    have hTU_card : T_U.card = T.card := liftSubset_card U' T
    -- Explicit bijection φ : Fin T_U.card ≃ Fin T.card satisfying embedFin T_U a = embedFin U' (embedFin T (φ a))
    have hmem_emb : ∀ a : Fin T_U.card, ∃ b : Fin T.card, embedFin U' (embedFin T b) = embedFin T_U a := by
      intro a
      rcases Finset.mem_map.mp (embedFin_mem T_U a) with ⟨k, hkT, hkeq⟩
      have h1 : k ∈ Finset.univ.map (embedFin T) := by
        change k ∈ liftSubset T Finset.univ; rwa [liftSubset_univ T]
      rcases Finset.mem_map.mp h1 with ⟨b, _, rfl⟩
      exact ⟨b, hkeq⟩
    let φFun : Fin T_U.card → Fin T.card := fun a => Classical.choose (hmem_emb a)
    have hφ_eq : ∀ a : Fin T_U.card, embedFin U' (embedFin T (φFun a)) = embedFin T_U a :=
      fun a => Classical.choose_spec (hmem_emb a)
    have hφ_inj : Function.Injective φFun := by
      intro a₁ a₂ h
      have h1 : embedFin T_U a₁ = embedFin T_U a₂ := by rw [← hφ_eq a₁, ← hφ_eq a₂, h]
      exact (embedFin T_U).injective h1
    have hφ_bij : Function.Bijective φFun :=
      (Fintype.bijective_iff_injective_and_card φFun).mpr ⟨hφ_inj, by simp [hTU_card]⟩
    let φ : Fin T_U.card ≃ Fin T.card := Equiv.ofBijective φFun hφ_bij
    let y' : Fin T_U.card → ℝ := fun a => y (φ a)
    have hy'_sum : ∑ a : Fin T_U.card, y' a = 0 := by
      dsimp [y']; rw [Equiv.sum_comp φ y]; exact hy_sum
    have hy'_A : ∑ a ∈ Finset.univ.filter (fun a : Fin T_U.card => embedFin T_U a ∈ A_box), y' a = 0 := by
      rcases hT_side with hTA | hTB
      · have hall : Finset.univ.filter (fun a : Fin T_U.card => embedFin T_U a ∈ A_box) = Finset.univ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [← hφ_eq a]
          exact (Finset.mem_filter.mp (hTA (embedFin_mem T (φFun a)))).2
        rw [hall]; exact hy'_sum
      · have hemp : Finset.univ.filter (fun a : Fin T_U.card => embedFin T_U a ∈ A_box) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [← hφ_eq a]
          have hB := (Finset.mem_filter.mp (hTB (embedFin_mem T (φFun a)))).2
          exact Finset.disjoint_right.mp hdisj_box hB
        rw [hemp, Finset.sum_empty]
    have hy'_B : ∑ a ∈ Finset.univ.filter (fun a : Fin T_U.card => embedFin T_U a ∈ B_box), y' a = 0 := by
      rcases hT_side with hTA | hTB
      · have hemp : Finset.univ.filter (fun a : Fin T_U.card => embedFin T_U a ∈ B_box) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [← hφ_eq a]
          have hA := (Finset.mem_filter.mp (hTA (embedFin_mem T (φFun a)))).2
          exact Finset.disjoint_left.mp hdisj_box hA
        rw [hemp, Finset.sum_empty]
      · have hall : Finset.univ.filter (fun a : Fin T_U.card => embedFin T_U a ∈ B_box) = Finset.univ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [← hφ_eq a]
          exact (Finset.mem_filter.mp (hTB (embedFin_mem T (φFun a)))).2
        rw [hall]; exact hy'_sum
    have hraw := hbox_cap T_U hTU_sub y' hy'_A hy'_B
    have hq_eq : quadForm (adjMat (inducedFinGraph G' T_U)) y' =
        quadForm (adjMat (inducedFinGraph G'' T)) y := by
      unfold quadForm
      have h1 : ∀ a₁ a₂ : Fin T_U.card,
          adjMat (inducedFinGraph G' T_U) a₁ a₂ = adjMat (inducedFinGraph G'' T) (φ a₁) (φ a₂) := by
        intro a₁ a₂
        change adjMat G' (embedFin T_U a₁) (embedFin T_U a₂) =
          adjMat G' (embedFin U' (embedFin T (φFun a₁))) (embedFin U' (embedFin T (φFun a₂)))
        rw [hφ_eq a₁, hφ_eq a₂]
      simp_rw [h1]
      calc ∑ a₁ : Fin T_U.card, ∑ a₂ : Fin T_U.card,
              y (φ a₁) * adjMat (inducedFinGraph G'' T) (φ a₁) (φ a₂) * y (φ a₂)
          = ∑ a₁ : Fin T_U.card, ∑ b₂ : Fin T.card,
              y (φ a₁) * adjMat (inducedFinGraph G'' T) (φ a₁) b₂ * y b₂ :=
            Finset.sum_congr rfl (fun a₁ _ => Equiv.sum_comp φ (fun b₂ =>
              y (φ a₁) * adjMat (inducedFinGraph G'' T) (φ a₁) b₂ * y b₂))
        _ = ∑ b₁ : Fin T.card, ∑ b₂ : Fin T.card,
              y b₁ * adjMat (inducedFinGraph G'' T) b₁ b₂ * y b₂ :=
            Equiv.sum_comp φ (fun b₁ => ∑ b₂ : Fin T.card,
              y b₁ * adjMat (inducedFinGraph G'' T) b₁ b₂ * y b₂)
    have hnorm_eq : ∑ a : Fin T_U.card, (y' a) ^ 2 = ∑ b : Fin T.card, (y b) ^ 2 :=
      Equiv.sum_comp φ (fun b => (y b) ^ 2)
    rw [hq_eq, hnorm_eq, hTU_card] at hraw
    have hcoef : (6 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) * combDensity G' Finset.univ * (T.card : ℝ) ≤
        (48 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) * combDensity G'' Finset.univ * (T.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hp'_le_8p''
        (by positivity : 0 ≤ (6 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2))
      have h2 := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg T.card)
      have heq : (6 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) * (8 * combDensity G'' Finset.univ) * (T.card : ℝ) =
          (48 * 4.25 * (r : ℝ) ^ 2 / (L : ℝ) ^ 2) * combDensity G'' Finset.univ * (T.card : ℝ) := by ring
      linarith only [h2, heq]
    exact le_trans hraw (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  refine ⟨U'.card, G'', inferInstance, A', B', fun R'' => liftSubset U (liftSubset U' R''),
    le_trans hU'_le_U hU_le_n, hU'2, hp''_pos, hm''_lb, hm''p''_lb,
    hasAllScaleCap_inducedFinGraph G' hacU', hdisj', hunion', hcap_full, hcap_single,
    fun _ _ => trivial, ?_⟩
  intro ε_lift R'' hreg hpos
  refine ⟨isNearlyRegular_liftSubset G U (liftSubset U' R'') (1 + ε_lift)
      (isNearlyRegular_liftSubset G' U' R'' (1 + ε_lift) hreg),
    hasPosMinDeg_liftSubset G U (liftSubset U' R'') (hasPosMinDeg_liftSubset G' U' R'' hpos), ?_⟩
  rw [liftSubset_card, liftSubset_card]

/-! ### Part 5A: Theorem 3(2A) — Primary Synergy Bound (`Gate 2 × Gate 3`, True `poly_r(ε)` for `p ≤ 1/2`) -/

/-- Primary Synergy density-increment exponent `E_syn(ε) = 500 (ln(e/ε))^{1/3} / ε`. -/
noncomputable def E_syn (ε : ℝ) : ℝ :=
  500 * (L_eps ε) ^ ((1 : ℝ) / 3) / ε

/-- Primary Synergy single-box density threshold `c_1^{syn}(ε) = ε^{3/2} / (200000 √L)`. -/
noncomputable def c1_syn (ε : ℝ) : ℝ :=
  ε ^ ((3 : ℝ) / 2) / (200000 * Real.sqrt (L_eps ε))

/-- Primary Synergy grid resolution `L_syn(r, ε) = ⌈1300000 r ε^{-7/4} L^{1/4} √(ln(40/ε))⌉₊`. -/
noncomputable def L_syn (r : ℕ) (ε : ℝ) : ℕ :=
  ⌈1300000 * (r : ℝ) * ε ^ (-(7 : ℝ) / 4) * (L_eps ε) ^ ((1 : ℝ) / 4) *
    Real.sqrt (Real.log (40 / ε))⌉₊

/-- Primary Synergy `c_lb^{syn}(r, ε) = 1 / (10 L_syn^{2r} 8^{E_syn})`. -/
noncomputable def c_lb_syn (r : ℕ) (ε : ℝ) : ℝ :=
  1 / (10 * ((L_syn r ε : ℝ) ^ r) ^ 2 * (8 : ℝ) ^ (E_syn ε))

/-- Primary Synergy `c_sub^{syn}(r, ε) = (1/9) (c_1^{syn})^4 c_lb^{syn}` (`c_1^4` collapse via `G3-1`!). -/
noncomputable def c_sub_syn (r : ℕ) (ε : ℝ) : ℝ :=
  (1 / 9 : ℝ) * (c1_syn ε) ^ 4 * c_lb_syn r ε

/-- Primary Synergy true polynomial prefactor `c_r^{poly}(ε) = (ε / (92 ln(40/ε))) (c_1^{syn})^4 / (90 L_syn^{2r})`. -/
noncomputable def c_r_poly (r : ℕ) (ε : ℝ) : ℝ :=
  ε / (92 * Real.log (40 / ε)) * ((c1_syn ε) ^ 4 / (90 * ((L_syn r ε : ℝ) ^ r) ^ 2))

/-- Primary Synergy sparse threshold `n_1^{syn}(r, ε, β)`. -/
noncomputable def M_syn_sparse (r : ℕ) (ε β : ℝ) : ℝ :=
  800000 * (Real.log (40 / ε)) ^ 2 / (β * ε ^ 3 * c1_syn ε * (c_sub_syn r ε) ^ 2)

noncomputable def n1_syn (r : ℕ) (ε β : ℝ) : ℝ :=
  (2 * M_syn_sparse r ε β * Real.log (6 * M_syn_sparse r ε β)) ^ (4 / β)

lemma c_r_poly_mul_eight_eq (r : ℕ) (ε : ℝ) :
    c_r_poly r ε * (8 : ℝ) ^ (-E_syn ε) =
      ε / (92 * Real.log (40 / ε)) * c_sub_syn r ε := by
  unfold c_r_poly c_sub_syn c_lb_syn
  rw [Real.rpow_neg (by norm_num), inv_eq_one_div]; ring

lemma L_syn_pos {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ L_syn r ε := by
  have hL1 : 1 ≤ L_eps ε := L_eps_ge_one hε0 hε1
  have hlog40 : (3 : ℝ) < Real.log (40 / ε) := by
    have h := Real.log_le_log (by norm_num) (show (40 : ℝ) ≤ 40 / ε by rw [le_div_iff₀ hε0]; linarith)
    linarith [log_40_bounds.1]
  have hsqlog : (1 : ℝ) < Real.sqrt (Real.log (40 / ε)) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hεneg : (1 : ℝ) ≤ ε ^ (-(7 : ℝ) / 4) := by
    rw [show -(7 : ℝ) / 4 = -((7 : ℝ) / 4) by ring, Real.rpow_neg hε0.le, one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)]
    exact Real.rpow_le_one hε0.le hε1 (by norm_num)
  have hL14 : (1 : ℝ) ≤ (L_eps ε) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hL1 (by norm_num)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hval : (1 : ℝ) ≤ 1300000 * (r : ℝ) * ε ^ (-(7 : ℝ) / 4) * (L_eps ε) ^ ((1 : ℝ) / 4) *
      Real.sqrt (Real.log (40 / ε)) := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) * ε ^ (-(7 : ℝ) / 4) := by nlinarith
    have h2 : (1 : ℝ) ≤ (r : ℝ) * ε ^ (-(7 : ℝ) / 4) * (L_eps ε) ^ ((1 : ℝ) / 4) := by nlinarith
    nlinarith
  unfold L_syn
  exact_mod_cast (le_trans hval (Nat.le_ceil _))

/-- Numeric spectral-cap clearance for Theorem 3(2A) Subcase 1 (`G3-1`) and Subcase 2 (`G3-5`). -/
lemma syn_spectral_clearances {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / ((L_syn r ε : ℝ) ^ 2 * c1_syn ε) ≤
      (1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε)))) ∧
    ((1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε +
      48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2 +
      67.4 * c1_syn ε + 13.14 * (1.34 / (E_syn ε) ^ ((3 : ℝ) / 2)) ≤ κ_max_g3_5 ε) := by
  set L := L_eps ε
  have hL1 : 1 ≤ L := L_eps_ge_one hε0 hε1
  have hLpos : 0 < L := by linarith
  have hsqL : 1 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) hLpos.le, one_pow]; exact hL1
  have hlog40 : (3 : ℝ) < Real.log (40 / ε) := by
    have h := Real.log_le_log (by norm_num) (show (40 : ℝ) ≤ 40 / ε by rw [le_div_iff₀ hε0]; linarith)
    linarith [log_40_bounds.1]
  have hL_ge : 1300000 * (r : ℝ) * ε ^ (-(7 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) *
      Real.sqrt (Real.log (40 / ε)) ≤ (L_syn r ε : ℝ) := Nat.le_ceil _
  have hLsq_ge : 1690000000000 * (r : ℝ) ^ 2 * ε ^ (-(7 : ℝ) / 2) * Real.sqrt L * Real.log (40 / ε) ≤
      (L_syn r ε : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hL_ge 2
    have hlhs : (1300000 * (r : ℝ) * ε ^ (-(7 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) *
        Real.sqrt (Real.log (40 / ε))) ^ 2 =
        1690000000000 * (r : ℝ) ^ 2 * ε ^ (-(7 : ℝ) / 2) * Real.sqrt L * Real.log (40 / ε) := by
      have hεp : (ε ^ (-(7 : ℝ) / 4)) ^ 2 = ε ^ (-(7 : ℝ) / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε0.le]; congr 1; ring
      have hLp : (L ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt L := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLpos.le, Real.sqrt_eq_rpow]; congr 1; ring
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hεp, hLp, Real.sq_sqrt (by linarith)]; ring
    linarith
  have hc1_pos : 0 < c1_syn ε := by unfold c1_syn; positivity
  have hε32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  -- Part 1: Subcase 1 cap
  have hpart1 : 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / ((L_syn r ε : ℝ) ^ 2 * c1_syn ε) ≤
      (1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) := by
    have hprod_ge : 8450000 * (r : ℝ) ^ 2 * Real.log (40 / ε) / ε ^ 2 ≤
        (L_syn r ε : ℝ) ^ 2 * c1_syn ε := by
      have hmul := mul_le_mul_of_nonneg_right hLsq_ge hc1_pos.le
      have hlhs : 1690000000000 * (r : ℝ) ^ 2 * ε ^ (-(7 : ℝ) / 2) * Real.sqrt L * Real.log (40 / ε) *
          c1_syn ε = 8450000 * (r : ℝ) ^ 2 * Real.log (40 / ε) / ε ^ 2 := by
        unfold c1_syn
        have hε_comb : ε ^ (-(7 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2) = (ε ^ 2)⁻¹ := by
          rw [← Real.rpow_add hε0, show -(7 : ℝ) / 2 + 3 / 2 = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg hε0.le, Real.rpow_natCast]
        have hsqne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hLpos).ne'
        calc 1690000000000 * (r : ℝ) ^ 2 * ε ^ (-(7 : ℝ) / 2) * Real.sqrt L * Real.log (40 / ε) *
              (ε ^ ((3 : ℝ) / 2) / (200000 * Real.sqrt L))
            = (1690000000000 / 200000 : ℝ) * (r : ℝ) ^ 2 * Real.log (40 / ε) *
              (Real.sqrt L / Real.sqrt L) * (ε ^ (-(7 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2)) := by ring
          _ = 8450000 * (r : ℝ) ^ 2 * Real.log (40 / ε) / ε ^ 2 := by
              rw [div_self hsqne, hε_comb, div_eq_mul_inv]; ring
      linarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    rw [show (1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) =
        ε ^ 2 / (38400 * Real.log (40 / ε)) by ring]
    have hstep1 : 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / ((L_syn r ε : ℝ) ^ 2 * c1_syn ε) ≤
        48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (8450000 * (r : ℝ) ^ 2 * Real.log (40 / ε) / ε ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
    have hstep2 : 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 /
        (8450000 * (r : ℝ) ^ 2 * Real.log (40 / ε) / ε ^ 2) =
        (48 * 4.25 * (40 / 39 : ℝ) / 8450000) * (ε ^ 2 / Real.log (40 / ε)) := by
      field_simp [hr_pos.ne', hε0.ne', (by linarith : Real.log (40 / ε) ≠ 0)]
    have hnum : 48 * 4.25 * (40 / 39 : ℝ) / 8450000 ≤ 1 / 38400 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ ε ^ 2 / Real.log (40 / ε))
    have hrhs : (1 / 38400 : ℝ) * (ε ^ 2 / Real.log (40 / ε)) = ε ^ 2 / (38400 * Real.log (40 / ε)) := by ring
    linarith
  -- Part 2: Subcase 2 cap
  set F : ℝ := ε ^ ((3 : ℝ) / 2) / Real.sqrt L
  have hF_pos : 0 < F := div_pos hε32_pos (Real.sqrt_pos.mpr hLpos)
  have hterm1 : (1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε ≤ 0.000003 * F := by
    have hc1_eq : c1_syn ε = (1 / 200000 : ℝ) * F := by unfold c1_syn; dsimp [F]; ring
    have hcoef : (1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) ≤ 1 / 2 := by
      have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
      have hdiv : ε ^ 2 / (19200 * Real.log (40 / ε)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    rw [hc1_eq]; nlinarith
  have hterm2 : 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2 ≤ 0.000001 * F := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hLsq_simp : 1690000000000 * (r : ℝ) ^ 2 / F ≤ (L_syn r ε : ℝ) ^ 2 := by
      have hε_comp : ε ^ (-(3 : ℝ) / 2) ≤ ε ^ (-(7 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
      have hF_inv : 1 / F = ε ^ (-(3 : ℝ) / 2) * Real.sqrt L := by
        dsimp [F]; rw [one_div_div, div_eq_mul_inv, ← Real.rpow_neg hε0.le, mul_comm]
        congr 2; ring
      have h1 : 1690000000000 * (r : ℝ) ^ 2 / F =
          1690000000000 * (r : ℝ) ^ 2 * ε ^ (-(3 : ℝ) / 2) * Real.sqrt L := by
        rw [div_eq_mul_inv, ← one_div, hF_inv]; ring
      have h2 : 1690000000000 * (r : ℝ) ^ 2 * ε ^ (-(3 : ℝ) / 2) * Real.sqrt L ≤
          1690000000000 * (r : ℝ) ^ 2 * ε ^ (-(7 : ℝ) / 2) * Real.sqrt L * Real.log (40 / ε) := by
        have ha := mul_le_mul_of_nonneg_left hε_comp (by positivity : 0 ≤ 1690000000000 * (r : ℝ) ^ 2)
        have hb := mul_le_mul_of_nonneg_right ha (Real.sqrt_pos.mpr hLpos).le
        have hc : 1690000000000 * (r : ℝ) ^ 2 * ε ^ (-(7 : ℝ) / 2) * Real.sqrt L * 1 ≤
            1690000000000 * (r : ℝ) ^ 2 * ε ^ (-(7 : ℝ) / 2) * Real.sqrt L * Real.log (40 / ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith
    have hstep := div_le_div_of_nonneg_left (by positivity : 0 ≤ 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2)
      (by positivity) hLsq_simp
    have hrhs : 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (1690000000000 * (r : ℝ) ^ 2 / F) =
        (48 * 4.25 * (40 / 39 : ℝ) / 1690000000000) * F := by
      field_simp [hr_pos.ne', hF_pos.ne']
    have hnum : 48 * 4.25 * (40 / 39 : ℝ) / 1690000000000 ≤ 0.000001 := by norm_num
    nlinarith
  have hterm3 : 67.4 * c1_syn ε = 0.000337 * F := by unfold c1_syn; dsimp [F]; ring
  have hterm4 : 13.14 * (1.34 / (E_syn ε) ^ ((3 : ℝ) / 2)) ≤ 0.001575 * F := by
    have hE32_eq : (E_syn ε) ^ ((3 : ℝ) / 2) = (500 : ℝ) ^ ((3 : ℝ) / 2) / F := by
      unfold E_syn; dsimp [F]
      rw [Real.div_rpow (by positivity) hε0.le, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hLpos.le _),
          ← Real.rpow_mul hLpos.le, show ((1 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow]
      field_simp [hε32_pos.ne', (Real.sqrt_pos.mpr hLpos).ne']
    have h500_lo : (11180 : ℝ) < (500 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      have hsq : (22.36 : ℝ) < Real.sqrt 500 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    rw [hE32_eq, div_div_eq_mul_div, mul_comm (1.34 : ℝ), mul_div_assoc]
    have hnum : 13.14 * (1.34 / (500 : ℝ) ^ ((3 : ℝ) / 2)) ≤ 0.001575 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hnum hF_pos.le
    linarith
  have hκ_eq : κ_max_g3_5 ε = (1 / 480 : ℝ) * F := by unfold κ_max_g3_5; dsimp [F]; ring
  exact ⟨hpart1, by rw [hκ_eq]; linarith⟩

/-- Helper: rounding and output-coefficient comparisons for Theorem 3(2A) Subcase 2 (`G3-5` vs `G3-1`). -/
lemma syn_subcase2_round_and_coef {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (4610 * Real.sqrt (L_eps ε) / ε ^ ((5 : ℝ) / 2) ≤ 185000 * Real.log (40 / ε) / ε ^ 3) ∧
    (ε / (92 * Real.log (40 / ε)) ≤ (1 / 14 : ℝ) * Real.sqrt (ε / L_eps ε)) := by
  have hL1 : 1 ≤ L_eps ε := L_eps_ge_one hε0 hε1
  have hLpos : 0 < L_eps ε := by linarith only [hL1]
  have hL_lt : L_eps ε < Real.log (40 / ε) := by
    unfold L_eps
    rw [show (40 / ε : ℝ) = 40 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith [log_40_bounds.1]
  have hsqε : Real.sqrt ε ≤ 1 := by
    calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
      _ = 1 := Real.sqrt_one
  constructor
  · have hsqL_le : Real.sqrt (L_eps ε) ≤ Real.log (40 / ε) := by
      have h1 : Real.sqrt (L_eps ε) ≤ L_eps ε := by
        rw [Real.sqrt_le_left hLpos.le]; nlinarith only [hL1]
      linarith only [h1, hL_lt]
    have hε_pow : ε ^ ((5 : ℝ) / 2) = ε ^ 2 * Real.sqrt ε := by
      rw [show ((5 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_two, Real.sqrt_eq_rpow]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hε0 _) (pow_pos hε0 3), hε_pow]
    have h4 : ε ≤ Real.sqrt ε := by
      have hsq := Real.sq_sqrt hε0.le
      nlinarith only [hsq, hsqε, Real.sqrt_nonneg ε]
    have h5 : 4610 * Real.sqrt (L_eps ε) * ε ≤ 185000 * Real.log (40 / ε) * Real.sqrt ε := by
      nlinarith only [hsqL_le, h4, hε0, Real.sqrt_nonneg (L_eps ε), Real.sqrt_nonneg ε]
    have hmul := mul_le_mul_of_nonneg_right h5 (sq_nonneg ε)
    have hl : 4610 * Real.sqrt (L_eps ε) * ε ^ 3 = 4610 * Real.sqrt (L_eps ε) * ε * ε ^ 2 := by ring
    have hr : 185000 * Real.log (40 / ε) * (ε ^ 2 * Real.sqrt ε) = 185000 * Real.log (40 / ε) * Real.sqrt ε * ε ^ 2 := by ring
    linarith only [hmul, hl, hr]
  · have hle1 : ε / L_eps ε ≤ 1 := by rw [div_le_one hLpos]; linarith only [hε1, hL1]
    have hsq : ε / L_eps ε ≤ Real.sqrt (ε / L_eps ε) := by
      have hsq_eq := Real.sq_sqrt (div_nonneg hε0.le hLpos.le)
      have hle1' : Real.sqrt (ε / L_eps ε) ≤ 1 := by
        calc Real.sqrt (ε / L_eps ε) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle1
          _ = 1 := Real.sqrt_one
      nlinarith only [hsq_eq, hle1', Real.sqrt_nonneg (ε / L_eps ε)]
    have hdiv : ε / Real.log (40 / ε) ≤ ε / L_eps ε :=
      div_le_div_of_nonneg_left hε0.le hLpos hL_lt.le
    have hrew : ε / (92 * Real.log (40 / ε)) = (1 / 92 : ℝ) * (ε / Real.log (40 / ε)) := by ring
    rw [hrew]; linarith only [hdiv, hsq, Real.sqrt_nonneg (ε / L_eps ε)]

/-- Helper (Subcase 1 of Theorem 3(2A)): single-box extraction via `Lemma G2.3` + `G3-1` core. -/
lemma syn_subcase1_extract {n r m'' : ℕ} (hm''_le_n : m'' ≤ n)
    (G'' : SimpleGraph (Fin m'')) [DecidableRel G''.Adj]
    (A' B' : Finset (Fin m'')) (hdisj : Disjoint A' B') (hunion : A' ∪ B' = Finset.univ)
    {ε Λ m_lb m_sub : ℝ} (hr1 : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hp''_pos : 0 < combDensity G'' Finset.univ)
    (hac'' : HasAllScaleCap G'' Finset.univ (E_syn ε))
    (hm_sub_eq : m_sub = (1 / 9 : ℝ) * (c1_syn ε) ^ 4 * m_lb)
    (hm_sub_ge : m0_g3_5 ε ≤ m_sub)
    (hm''_ge_lb : m_lb ≤ (m'' : ℝ))
    (hm''p''_ge_lb : m_lb ≤ combDensity G'' Finset.univ * (m'' : ℝ))
    (hΛ : Λ ≤ (39 / 80 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε * m_sub)
    (hround : (185000 * Real.log (40 / ε) / ε ^ 3) * Real.log (2 * (n : ℝ) + 1) ≤
      (39 / 40 : ℝ) * c1_syn ε * m_sub)
    (hbox_single : ∀ T : Finset (Fin m''), (T ⊆ A' ∨ T ⊆ B') →
      CenteredSpectralCap (adjMat (inducedFinGraph G'' T))
        (Λ + (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) *
          combDensity G'' Finset.univ * (T.card : ℝ)))
    (hnot_sub2 : ¬ ((1 / 3 : ℝ) ≤ (A'.card : ℝ) / (m'' : ℝ) ∧
        (A'.card : ℝ) / (m'' : ℝ) ≤ 2 / 3 ∧
        combDensity G'' A' < c1_syn ε * combDensity G'' Finset.univ ∧
        combDensity G'' B' < c1_syn ε * combDensity G'' Finset.univ)) :
    ∃ R'' : Finset (Fin m''),
      IsNearlyRegular G'' R'' (1 + ε) ∧
      HasPosMinDeg G'' R'' ∧
      ε / (92 * Real.log (40 / ε)) * m_sub < (R''.card : ℝ) := by
  have hL1 : 1 ≤ L_eps ε := L_eps_ge_one hε0 hε1
  have hL13 : 1 ≤ (L_eps ε) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hL1 (by norm_num)
  have hEsyn_ge500 : 500 ≤ E_syn ε := by unfold E_syn; rw [le_div_iff₀ hε0]; nlinarith only [hL13, hε1]
  have hc1_pos : 0 < c1_syn ε := by unfold c1_syn; positivity
  have hc1_le : c1_syn ε ≤ 0.001 := by
    unfold c1_syn
    have hε32 : ε ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
    have hsqL1 : 1 ≤ Real.sqrt (L_eps ε) := by rw [Real.le_sqrt (by norm_num) (by linarith only [hL1]), one_pow]; exact hL1
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hε32, hsqL1]
  have hm0_gt : (8960 : ℝ) < m0_g3_5 ε := m0_g3_5_ge_8960 hε0 hε1
  have hm_sub_lt_lb : m_sub < m_lb := by
    have hc4 : (c1_syn ε) ^ 4 < 1 := pow_lt_one₀ hc1_pos.le (by linarith only [hc1_le]) (by norm_num)
    have hlb_pos : 0 < m_lb := by
      have : 0 < m_sub := lt_of_lt_of_le (by linarith only [hm0_gt]) hm_sub_ge
      rw [hm_sub_eq] at this; exact pos_of_mul_pos_right this (by positivity)
    rw [hm_sub_eq]; nlinarith only [hc4, hlb_pos, hc1_pos]
  have hm''_gt_8960 : (8960 : ℝ) < (m'' : ℝ) := by linarith only [hm0_gt, hm_sub_ge, hm_sub_lt_lb, hm''_ge_lb]
  have hclear := syn_spectral_clearances hr1 hε0 hε1
  have hlog40_pos : 0 < Real.log (40 / ε) := by
    have h := Real.log_le_log (by norm_num) (show (40 : ℝ) ≤ 40 / ε by rw [le_div_iff₀ hε0]; linarith only [hε1])
    linarith [log_40_bounds.1]
  set γ : ℝ := (A'.card : ℝ) / (m'' : ℝ)
  have hQ_ex : ∃ Q : Finset (Fin m''), (Q ⊆ A' ∨ Q ⊆ B') ∧
      (1 / 3 : ℝ) * (m'' : ℝ) ≤ (Q.card : ℝ) ∧
      c1_syn ε * combDensity G'' Finset.univ ≤ combDensity G'' Q := by
    have hcard_sum : A'.card + B'.card = m'' := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hcard_r : (A'.card : ℝ) + (B'.card : ℝ) = (m'' : ℝ) := by exact_mod_cast hcard_sum
    by_cases hγ1 : γ < 1 / 3
    · have hB_ge : (2 / 3 : ℝ) * (m'' : ℝ) ≤ (B'.card : ℝ) := by
        have hA_lt : (A'.card : ℝ) < (1 / 3 : ℝ) * (m'' : ℝ) := (div_lt_iff₀ (by linarith only [hm''_gt_8960])).mp hγ1
        linarith only [hcard_r, hA_lt]
      have hdB := lemma_g2_3_subcase1a_density (by linarith only [hm''_gt_8960]) G''
        (by linarith only [hEsyn_ge500]) hp''_pos hac'' B' hB_ge
      exact ⟨B', Or.inr subset_rfl, by linarith only [hB_ge, hm''_gt_8960], by nlinarith only [hdB, hc1_le, hp''_pos]⟩
    · push Not at hγ1
      by_cases hγ2 : 2 / 3 < γ
      · have hA_ge : (2 / 3 : ℝ) * (m'' : ℝ) ≤ (A'.card : ℝ) :=
          ((lt_div_iff₀ (by linarith only [hm''_gt_8960])).mp hγ2).le
        have hdA := lemma_g2_3_subcase1a_density (by linarith only [hm''_gt_8960]) G''
          (by linarith only [hEsyn_ge500]) hp''_pos hac'' A' hA_ge
        exact ⟨A', Or.inl subset_rfl, by linarith only [hA_ge, hm''_gt_8960], by nlinarith only [hdA, hc1_le, hp''_pos]⟩
      · push Not at hγ2
        have hA_ge : (1 / 3 : ℝ) * (m'' : ℝ) ≤ (A'.card : ℝ) := (le_div_iff₀ (by linarith only [hm''_gt_8960])).mp hγ1
        have hB_ge : (1 / 3 : ℝ) * (m'' : ℝ) ≤ (B'.card : ℝ) := by
          have hA_le : (A'.card : ℝ) ≤ (2 / 3 : ℝ) * (m'' : ℝ) := (div_le_iff₀ (by linarith only [hm''_gt_8960])).mp hγ2
          linarith only [hcard_r, hA_le]
        by_cases hdA : c1_syn ε * combDensity G'' Finset.univ ≤ combDensity G'' A'
        · exact ⟨A', Or.inl subset_rfl, hA_ge, hdA⟩
        · push Not at hdA
          have hdB : c1_syn ε * combDensity G'' Finset.univ ≤ combDensity G'' B' := by
            by_contra hlt; push Not at hlt
            exact hnot_sub2 ⟨hγ1, hγ2, hdA, hlt⟩
          exact ⟨B', Or.inr subset_rfl, hB_ge, hdB⟩
  rcases hQ_ex with ⟨Q, hQ_side, hQ_size, hQ_dens⟩
  have hEtgt_eq : Real.log (1 / (1 / 4 : ℝ)) / Real.log (1 + (1 : ℝ)) = 2 := by
    rw [show (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        show (1 + (1 : ℝ)) = 2 by norm_num, Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    push_cast; field_simp [hlog2]
  have hm_sub_le_arg : m_sub ≤ (1 / 9 : ℝ) * (c1_syn ε) ^ (2 * (Real.log (1 / (1 / 4 : ℝ)) / Real.log (1 + (1 : ℝ)))) * (m'' : ℝ) := by
    rw [hEtgt_eq, show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hm_sub_eq]
    exact mul_le_mul_of_nonneg_left hm''_ge_lb (by positivity)
  rcases lemma_g2_3_single_box_di_termination G'' (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hc1_pos (by linarith only [hc1_le])
      hp''_pos hac'' (by rw [hEtgt_eq]; linarith only [hEsyn_ge500]) Q hQ_size hQ_dens
      (by linarith only [hm0_gt, hm_sub_ge, hm_sub_le_arg])
      (by linarith only [hm0_gt, hm_sub_ge, hm_sub_le_arg]) with
    ⟨T, hTQ, hT_sub, hT40, hT_dens, hT_prod, hT_cap⟩
  have hT_sub_m_sub : m_sub ≤ (T.card : ℝ) := le_trans hm_sub_le_arg hT_sub
  have hT_side : T ⊆ A' ∨ T ⊆ B' := hQ_side.imp (hTQ.trans ·) (hTQ.trans ·)
  let G_T := inducedFinGraph G'' T
  have hT_le_n : T.card ≤ n := le_trans (by have := Finset.card_le_univ T; rwa [Fintype.card_fin] at this) hm''_le_n
  have hpT_eq : combDensity G_T Finset.univ = combDensity G'' T := combDensity_inducedFinGraph G'' T
  have hpT_pos : 0 < combDensity G_T Finset.univ := by rw [hpT_eq]; exact lt_of_lt_of_le (by positivity) hT_dens
  have hT_prod' : (39 / 40 : ℝ) * c1_syn ε * m_sub ≤ ((T.card : ℝ) - 1) * combDensity G_T Finset.univ := by
    rw [hpT_eq]
    have h1 : (39 / 40 : ℝ) * c1_syn ε * ((1 / 9 : ℝ) * (c1_syn ε) ^ 4 * m_lb) ≤
        (39 / 40 : ℝ) * c1_syn ε * ((1 / 9 : ℝ) * (c1_syn ε) ^ (2 * (Real.log (1 / (1 / 4 : ℝ)) / Real.log (1 + (1 : ℝ)))) * (m'' : ℝ)) *
          combDensity G'' Finset.univ := by
      rw [hEtgt_eq, show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hmul := mul_le_mul_of_nonneg_left hm''p''_ge_lb
        (by positivity : 0 ≤ (39 / 40 : ℝ) * c1_syn ε * ((1 / 9 : ℝ) * (c1_syn ε) ^ 4))
      have hl : (39 / 40 : ℝ) * c1_syn ε * ((1 / 9 : ℝ) * (c1_syn ε) ^ 4) * m_lb =
          (39 / 40 : ℝ) * c1_syn ε * ((1 / 9 : ℝ) * (c1_syn ε) ^ 4 * m_lb) := by ring
      have hr : (39 / 40 : ℝ) * c1_syn ε * ((1 / 9 : ℝ) * (c1_syn ε) ^ 4) * (combDensity G'' Finset.univ * (m'' : ℝ)) =
          (39 / 40 : ℝ) * c1_syn ε * ((1 / 9 : ℝ) * (c1_syn ε) ^ 4 * (m'' : ℝ)) * combDensity G'' Finset.univ := by ring
      linarith only [hmul, hl, hr]
    rw [← hm_sub_eq] at h1
    exact le_trans h1 hT_prod
  have hspec_T_raw := hbox_single T hT_side
  have hspec_T : CenteredSpectralCap (adjMat G_T)
      (ε ^ 2 / (19200 * Real.log (40 / ε)) * (((T.card : ℝ) - 1) * combDensity G_T Finset.univ)) := by
    refine ⟨mul_nonneg (by positivity) (mul_nonneg
      (by
        have hT40r : (40 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT40
        linarith only [hT40r])
      hpT_pos.le), fun x hx => ?_⟩
    have h1 := hspec_T_raw.2 x hx
    have hcap_le : Λ + (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) *
        combDensity G'' Finset.univ * (T.card : ℝ) ≤
        ε ^ 2 / (19200 * Real.log (40 / ε)) * (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by
      have ha : Λ ≤ (1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) *
          (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by
        have hmul := mul_le_mul_of_nonneg_left hT_prod'
          (by positivity : 0 ≤ (1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))))
        have hl : (1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * ((39 / 40 : ℝ) * c1_syn ε * m_sub) =
            (39 / 80 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε * m_sub := by ring
        linarith only [hΛ, hmul, hl]
      have hb : (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) *
          combDensity G'' Finset.univ * (T.card : ℝ) ≤
          (1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) *
            (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by
        have hT40r : (40 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT40
        have hm1 : (T.card : ℝ) ≤ (40 / 39 : ℝ) * ((T.card : ℝ) - 1) := by linarith only [hT40r]
        have hp_rel : combDensity G'' Finset.univ ≤ combDensity G_T Finset.univ / c1_syn ε := by
          rw [le_div_iff₀ hc1_pos, hpT_eq]; linarith only [hT_dens]
        have hprod_rel : combDensity G'' Finset.univ * (T.card : ℝ) ≤
            ((40 / 39 : ℝ) / c1_syn ε) * (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by
          have hmul := mul_le_mul hp_rel hm1 (Nat.cast_nonneg T.card) (by positivity)
          have hr : combDensity G_T Finset.univ / c1_syn ε * ((40 / 39 : ℝ) * ((T.card : ℝ) - 1)) =
              ((40 / 39 : ℝ) / c1_syn ε) * (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by ring
          linarith only [hmul, hr]
        have hstep1 := mul_le_mul_of_nonneg_left hprod_rel
          (by positivity : 0 ≤ 48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2)
        have hstep2 := mul_le_mul_of_nonneg_right hclear.1
          (mul_nonneg (by linarith only [hT40r] : 0 ≤ (T.card : ℝ) - 1) hpT_pos.le)
        have heq : (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) * ((40 / 39 : ℝ) / c1_syn ε) =
            48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / ((L_syn r ε : ℝ) ^ 2 * c1_syn ε) := by ring
        have hstep1' : (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) *
            combDensity G'' Finset.univ * (T.card : ℝ) ≤
            (48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / ((L_syn r ε : ℝ) ^ 2 * c1_syn ε)) *
              (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by
          have hl : (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) * (combDensity G'' Finset.univ * (T.card : ℝ)) =
              (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) * combDensity G'' Finset.univ * (T.card : ℝ) := by ring
          have hr : (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) * (((40 / 39 : ℝ) / c1_syn ε) *
              (((T.card : ℝ) - 1) * combDensity G_T Finset.univ)) =
              (48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / ((L_syn r ε : ℝ) ^ 2 * c1_syn ε)) *
                (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by rw [← heq]; ring
          linarith only [hstep1, hl, hr]
        linarith only [hstep1', hstep2]
      linarith only [ha, hb]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcap_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hdisc_T : ∀ S : Finset (Fin T.card), (1 / 4 : ℝ) * (T.card : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G_T S : ℝ) ≤
        2 * combDensity G_T Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    have hraw := discrete_cap_inducedFinGraph G'' T hT_cap
    intro S hS; have h := hraw S hS; linarith only [h]
  rcases g3_1_core_extract hT_le_n G_T hε0 hε1 hspec_T (by linarith only [hm0_gt, hm_sub_ge, hT_sub_m_sub])
      hpT_pos hdisc_T le_rfl (le_trans hround hT_prod') with ⟨R_T, hRT_reg, hRT_pos, hRT_card⟩
  refine ⟨liftSubset T R_T, isNearlyRegular_liftSubset G'' T R_T (1 + ε) hRT_reg,
    hasPosMinDeg_liftSubset G'' T R_T hRT_pos, ?_⟩
  rw [liftSubset_card]
  have hmul := mul_le_mul_of_nonneg_left hT_sub_m_sub (by positivity : 0 ≤ ε / (92 * Real.log (40 / ε)))
  linarith only [hmul, hRT_card]

/-- **Theorem 3(2A.1) (Primary Synergy Dense Positive-Degree Bound — `Gate 2 × Gate 3`).**
For ALL `r ≥ 2`, `ε ∈ (0, 1]`, `d(G) ≥ p > 0`, `λ_{r+1}(A) ≤ Λ` (`Λ ≥ 0`), under explicit
non-asymptotic floors on `m_sub^{syn} = c_sub^{syn}(r, ε) p^{E_syn(ε) + 1} n`:
1. `f^+(G, 1 + ε) > c_r^{poly}(ε) 8^{-E_syn(ε)} p^{E_syn(ε) + 1} n`;
2. **Primary Synergy Simplification (`p ≤ 1/2`):** for EVERY `p ∈ (0, 1/2]`, `8^{-E_syn(ε)}`
   absorbs into `p^{3 E_syn(ε)}`, yielding a **true polynomial prefactor**:
   `f^+(G, 1 + ε) > c_r^{poly}(ε) p^{4 E_syn(ε) + 1} n`! -/
theorem theorem3_2A_dense_synergy {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hr : 2 ≤ r) {ε p Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p) (hΛ0 : 0 ≤ Λ)
    (hlam : EigenvalueLe (adjMat G) r Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm_sub_ge : m0_g3_5 ε ≤ c_sub_syn r ε * p ^ (E_syn ε + 1) * (n : ℝ))
    (hΛ : Λ ≤ (39 / 80 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε *
      (c_sub_syn r ε * p ^ (E_syn ε + 1) * (n : ℝ)))
    (hround : (185000 * Real.log (40 / ε) / ε ^ 3) * Real.log (2 * (n : ℝ) + 1) ≤
      (39 / 40 : ℝ) * c1_syn ε * (c_sub_syn r ε * p ^ (E_syn ε + 1) * (n : ℝ))) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      c_r_poly r ε * (8 : ℝ) ^ (-E_syn ε) * p ^ (E_syn ε + 1) * (n : ℝ) < (R.card : ℝ) ∧
      (p ≤ 1 / 2 → c_r_poly r ε * p ^ (4 * E_syn ε + 1) * (n : ℝ) < (R.card : ℝ)) := by
  have hr1 : 1 ≤ r := by omega
  have hL1 : 1 ≤ L_eps ε := L_eps_ge_one hε0 hε1
  have hLpos : 0 < L_eps ε := by linarith
  have hsqL1 : 1 ≤ Real.sqrt (L_eps ε) := by rw [Real.le_sqrt (by norm_num) hLpos.le, one_pow]; exact hL1
  have hL13 : 1 ≤ (L_eps ε) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hL1 (by norm_num)
  have hEsyn_ge500 : 500 ≤ E_syn ε := by unfold E_syn; rw [le_div_iff₀ hε0]; nlinarith
  have hEsyn_ge5 : E_g3_5 ε ≤ E_syn ε := by
    unfold E_g3_5 E_syn; exact div_le_div_of_nonneg_right (by linarith) hε0.le
  have hL_ge1 : 1 ≤ L_syn r ε := L_syn_pos hr1 hε0 hε1
  have hc1_pos : 0 < c1_syn ε := by unfold c1_syn; positivity
  have hc1_le : c1_syn ε ≤ 0.001 := by
    unfold c1_syn
    have hε32 : ε ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
    rw [div_le_iff₀ (by positivity)]; linarith
  have hp_le1 : p ≤ 1 := le_trans hdG (combDensity_le_one G Finset.univ (by simpa using hn))
  have hm0_gt : (8960 : ℝ) < m0_g3_5 ε := m0_g3_5_ge_8960 hε0 hε1
  set m_lb : ℝ := c_lb_syn r ε * p ^ (E_syn ε + 1) * (n : ℝ)
  set m_sub : ℝ := c_sub_syn r ε * p ^ (E_syn ε + 1) * (n : ℝ)
  have hm_sub_eq : m_sub = (1 / 9 : ℝ) * (c1_syn ε) ^ 4 * m_lb := by
    dsimp [m_sub, m_lb]; unfold c_sub_syn; ring
  have hm_sub_lt_lb : m_sub < m_lb := by
    have hc4 : (c1_syn ε) ^ 4 < 1 := pow_lt_one₀ hc1_pos.le (by linarith) (by norm_num)
    have hlb_pos : 0 < m_lb := by
      have : 0 < m_sub := lt_of_lt_of_le (by linarith) hm_sub_ge
      rw [hm_sub_eq] at this; exact pos_of_mul_pos_right this (by positivity)
    rw [hm_sub_eq]; nlinarith
  have hm20 : (500 : ℝ) ≤ p ^ (20 : ℝ) * (n : ℝ) := by
    have hclb_le1 : c_lb_syn r ε ≤ 1 := by
      unfold c_lb_syn; rw [div_le_one (by positivity)]
      have hLr : (1 : ℝ) ≤ (L_syn r ε : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hL_ge1)
      have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ E_syn ε := Real.one_le_rpow (by norm_num) (by linarith)
      nlinarith
    have hpE : p ^ (E_syn ε + 1) ≤ p ^ (20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp_le1 (by linarith)
    have h1 : m_lb ≤ p ^ (20 : ℝ) * (n : ℝ) := by
      dsimp [m_lb]
      have ha := mul_le_mul_of_nonneg_right hclb_le1 (mul_nonneg (Real.rpow_nonneg hp0.le (E_syn ε + 1)) (Nat.cast_nonneg n))
      have hb := mul_le_mul_of_nonneg_right hpE (Nat.cast_nonneg n)
      linarith only [ha, hb]
    linarith only [hm0_gt, hm_sub_ge, hm_sub_lt_lb, h1]
  -- Run shared Steps 1–3!
  rcases gate2_steps_1_to_3 G hn hr1 hL_ge1 hp0 hΛ0 (E_2 := E_syn ε) (by linarith only [hEsyn_ge500]) hlam hdG hm20 with
    ⟨m'', G'', _, A', B', lift, hm''_le_n, hm''2, hp''_pos, hm''_ge, hm''p''_ge,
      hac'', hdisj, hunion, hbox_full, hbox_single, _, hlift_ok⟩
  have hm''_ge_lb : m_lb ≤ (m'' : ℝ) := hm''_ge
  have hm''p''_ge_lb : m_lb ≤ combDensity G'' Finset.univ * (m'' : ℝ) := hm''p''_ge
  have hm''_gt_8960 : (8960 : ℝ) < (m'' : ℝ) := by linarith
  have hm''_40 : 40 ≤ m'' := by exact_mod_cast (by linarith : (40 : ℝ) ≤ (m'' : ℝ))
  have hclear := syn_spectral_clearances hr1 hε0 hε1
  have hlog40_pos : 0 < Real.log (40 / ε) := by
    have h := Real.log_le_log (by norm_num) (show (40 : ℝ) ≤ 40 / ε by rw [le_div_iff₀ hε0]; linarith)
    linarith [log_40_bounds.1]
  -- Extract R'' ⊆ Fin m'' with |R''| > (ε / (92 log(40/ε))) * m_sub
  have hR''_ex : ∃ R'' : Finset (Fin m''),
      IsNearlyRegular G'' R'' (1 + ε) ∧
      HasPosMinDeg G'' R'' ∧
      ε / (92 * Real.log (40 / ε)) * m_sub < (R''.card : ℝ) := by
    set γ : ℝ := (A'.card : ℝ) / (m'' : ℝ)
    by_cases hsub2 : (1 / 3 : ℝ) ≤ γ ∧ γ ≤ 2 / 3 ∧
        combDensity G'' A' < c1_syn ε * combDensity G'' Finset.univ ∧
        combDensity G'' B' < c1_syn ε * combDensity G'' Finset.univ
    · -- SUBCASE 2: Balanced sparse pair → Prop 2.4 + Lemma G2.4 + G3-5 Zero-Increment Core!
      rcases hsub2 with ⟨hγ_lo, hγ_hi, hdA, hdB⟩
      have hvar_raw := prop2_4_master_degree_variance hm''_40 G'' (by linarith) hp''_pos hac''
      have hC_lt : C_var_cf (E_syn ε) < 1.34 := by
        rcases hEsyn_ge500.eq_or_lt with hEq | hLt
        · rw [← hEq]; exact C_var_cf_500_lt
        · exact lt_trans (C_var_cf_strictAnti (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr (by linarith)) hLt) C_var_cf_500_lt
      set V : ℝ := 1.34 / (E_syn ε) ^ ((3 : ℝ) / 2)
      have hvar : degVar G'' ≤ V :=
        le_trans hvar_raw (div_le_div_of_nonneg_right hC_lt.le (Real.rpow_pos_of_pos (by linarith) _).le)
      set Λ_box : ℝ := Λ + (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) *
          combDensity G'' Finset.univ * (m'' : ℝ)
      have hspec_raw := lemma_g2_4_cut_vector_cap hm''_40 G'' A' B' hdisj hunion hγ_lo hγ_hi
        hc1_pos hc1_le (by dsimp [V]; positivity) (by dsimp [Λ_box]; positivity) hp''_pos hdA hdB hvar hbox_full
      set dbar'' : ℝ := ((m'' : ℝ) - 1) * combDensity G'' Finset.univ
      have hdbar''_pos : 0 < dbar'' := mul_pos (by linarith) hp''_pos
      have hdbar''_ge : (39 / 40 : ℝ) * m_lb ≤ dbar'' := by
        have hm1 : (39 / 40 : ℝ) * (m'' : ℝ) ≤ (m'' : ℝ) - 1 := by linarith
        have h1 := mul_le_mul_of_nonneg_right hm1 hp''_pos.le
        dsimp [dbar'']; linarith
      have hcap_le_κ : Λ_box + (67.4 * c1_syn ε + 13.14 * V) * dbar'' ≤ κ_max_g3_5 ε * dbar'' := by
        have hΛ_dbar : Λ / dbar'' ≤ (1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε := by
          rw [div_le_iff₀ hdbar''_pos]
          have h1 : (39 / 40 : ℝ) * m_sub ≤ dbar'' := by linarith
          have hmul := mul_le_mul_of_nonneg_left h1
            (by positivity : 0 ≤ (1 / 2 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε)
          linarith
        have hbox_dbar : (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) *
            combDensity G'' Finset.univ * (m'' : ℝ) / dbar'' ≤
            48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2 := by
          rw [div_le_iff₀ hdbar''_pos]
          have hm1 : (m'' : ℝ) ≤ (40 / 39 : ℝ) * ((m'' : ℝ) - 1) := by linarith only [hm''_gt_8960]
          have hmul := mul_le_mul_of_nonneg_left hm1
            (by positivity : 0 ≤ (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) * combDensity G'' Finset.univ)
          have hr : (48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) * combDensity G'' Finset.univ *
              ((40 / 39 : ℝ) * ((m'' : ℝ) - 1)) =
              (48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) * dbar'' := by
            dsimp [dbar'']; ring
          linarith only [hmul, hr]
        have htot_div : (Λ_box + (67.4 * c1_syn ε + 13.14 * V) * dbar'') / dbar'' ≤ κ_max_g3_5 ε := by
          have hsplit : (Λ_box + (67.4 * c1_syn ε + 13.14 * V) * dbar'') / dbar'' =
              Λ / dbar'' +
              ((48 * 4.25 * (r : ℝ) ^ 2 / (L_syn r ε : ℝ) ^ 2) * combDensity G'' Finset.univ * (m'' : ℝ)) / dbar'' +
              67.4 * c1_syn ε + 13.14 * V := by
            dsimp [Λ_box]; field_simp [hdbar''_pos.ne']; ring
          rw [hsplit]; linarith only [hΛ_dbar, hbox_dbar, hclear.2]
        exact (div_le_iff₀ hdbar''_pos).mp htot_div
      have hspec'' : CenteredSpectralCap (adjMat G'') (κ_max_g3_5 ε * dbar'') :=
        ⟨mul_nonneg (by unfold κ_max_g3_5; positivity) hdbar''_pos.le, fun x hx =>
          le_trans (hspec_raw.2 x hx)
            (mul_le_mul_of_nonneg_right hcap_le_κ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))⟩
      have hrc := syn_subcase2_round_and_coef hε0 hε1
      have hround'' : (4610 * Real.sqrt (L_eps ε) / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) ≤ dbar'' := by
        have hlog2n : 0 ≤ Real.log (2 * (n : ℝ) + 1) := Real.log_nonneg (by
          have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith only [hn2r])
        have ha := mul_le_mul_of_nonneg_right hrc.1 hlog2n
        have hb : (39 / 40 : ℝ) * c1_syn ε * m_sub ≤ (39 / 40 : ℝ) * m_lb := by
          have h1 : c1_syn ε * m_sub ≤ m_lb := by nlinarith only [hc1_le, hm_sub_lt_lb, hm0_gt, hm_sub_ge]
          linarith only [h1]
        linarith only [ha, hround, hb, hdbar''_ge]
      rcases theorem_g3_5_zero_increment_core hm''_le_n G'' hε0 hε1 hEsyn_ge5 hspec''
          (by linarith only [hm_sub_ge, hm_sub_lt_lb, hm''_ge_lb]) hp''_pos hac'' le_rfl hround'' with
        ⟨R'', hR''_reg, hR''_pos, hR''_card⟩
      refine ⟨R'', hR''_reg, hR''_pos, ?_⟩
      have h1 := mul_le_mul hrc.2 (by linarith only [hm_sub_lt_lb, hm''_ge_lb] : m_sub ≤ (m'' : ℝ))
        (by linarith only [hm0_gt, hm_sub_ge]) (by positivity)
      linarith only [h1, hR''_card]
    · -- SUBCASE 1: Single-box Q ⊆ A' or Q ⊆ B' → Lemma G2.3 at (1/4, 1, E_tgt = 2) → G3-1 Core!
      exact syn_subcase1_extract hm''_le_n G'' A' B' hdisj hunion hr1 hε0 hε1 hp''_pos hac''
        hm_sub_eq hm_sub_ge hm''_ge_lb hm''p''_ge_lb hΛ hround hbox_single hsub2
  rcases hR''_ex with ⟨R'', hR''_reg, hR''_pos, hR''_card⟩
  rcases hlift_ok ε R'' hR''_reg hR''_pos with ⟨hR_reg, hR_pos, hR_card_eq⟩
  refine ⟨lift R'', hR_reg, hR_pos, ?_, ?_⟩
  · rw [hR_card_eq, c_r_poly_mul_eight_eq]; dsimp [m_sub] at hR''_card; linarith
  · intro hp_half
    rw [hR_card_eq]
    have h8_ge : p ^ (3 * E_syn ε) ≤ (8 : ℝ) ^ (-E_syn ε) := by
      have h1 : p ^ (3 * E_syn ε) ≤ (1 / 2 : ℝ) ^ (3 * E_syn ε) :=
        Real.rpow_le_rpow hp0.le hp_half (by linarith)
      have h2 : (1 / 2 : ℝ) ^ (3 * E_syn ε) = (8 : ℝ) ^ (-E_syn ε) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num),
            show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
            mul_comm (3 : ℝ)]
      linarith
    have h1 : c_r_poly r ε * p ^ (4 * E_syn ε + 1) * (n : ℝ) ≤
        c_r_poly r ε * (8 : ℝ) ^ (-E_syn ε) * p ^ (E_syn ε + 1) * (n : ℝ) := by
      have hpow : p ^ (4 * E_syn ε + 1) = p ^ (3 * E_syn ε) * p ^ (E_syn ε + 1) := by
        rw [← Real.rpow_add hp0]; congr 1; ring
      rw [hpow]
      have hcr_nonneg : 0 ≤ c_r_poly r ε := by unfold c_r_poly; positivity
      have hmul := mul_le_mul_of_nonneg_left h8_ge hcr_nonneg
      have hmul2 := mul_le_mul_of_nonneg_right hmul (mul_nonneg (Real.rpow_nonneg hp0.le (E_syn ε + 1)) (Nat.cast_nonneg n))
      linarith
    have hmain : c_r_poly r ε * (8 : ℝ) ^ (-E_syn ε) * p ^ (E_syn ε + 1) * (n : ℝ) < (R''.card : ℝ) := by
      rw [c_r_poly_mul_eight_eq]; dsimp [m_sub] at hR''_card; linarith
    linarith

/-- Generic Turan-branch inequality: whenever `n ≥ 1`, `x = n^{β/4} ≥ 16`, `E ≥ 400`, and `3 (E + 1) < x`,
we have `n^{2β/(3(E+1))} ≤ n / (n^{1 - 3β/(4(E+1))} + 1)`. -/
lemma gate2_sparse_turan_step {n : ℕ} {β E : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hE : 400 ≤ E) (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_ge1 : (1 : ℝ) ≤ (n : ℝ))
    (hx_gt : (16 : ℝ) ≤ (n : ℝ) ^ (β / 4))
    (h3E_lt_x : 3 * (E + 1) < (n : ℝ) ^ (β / 4)) :
    let a : ℝ := 3 * β / (4 * (E + 1))
    let a' : ℝ := 2 * β / (3 * (E + 1))
    (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) := by
  intro a a'
  set x : ℝ := (n : ℝ) ^ (β / 4)
  have hlog_n : Real.log (n : ℝ) = (4 / β) * Real.log x := by
    dsimp [x]; rw [Real.log_rpow hn_pos]; field_simp [hβ0.ne']
  have ha_diff : a - a' = β / (12 * (E + 1)) := by
    dsimp [a, a']; field_simp [(by linarith only [hE] : E + 1 ≠ 0)]; ring
  have hcase1 : 1 + (n : ℝ) ^ (-(1 - a)) ≤ (n : ℝ) ^ (a - a') := by
    have hlin : 1 + (a - a') * Real.log (n : ℝ) ≤ (n : ℝ) ^ (a - a') := by
      rw [Real.rpow_def_of_pos hn_pos]
      have h1 := Real.add_one_le_exp (Real.log (n : ℝ) * (a - a'))
      have h2 : Real.log (n : ℝ) * (a - a') = (a - a') * Real.log (n : ℝ) := mul_comm _ _
      linarith only [h1, h2]
    have h1a : (1 / 4 : ℝ) ≤ 1 - a := by
      have ha_le : a ≤ 3 / 1600 := by
        dsimp [a]; rw [div_le_iff₀ (by linarith only [hE])]; linarith only [hβ1, hE]
      linarith only [ha_le]
    have hlogx_gt1 : (1 : ℝ) < Real.log x := by
      have hlt : Real.exp 1 < x := by linarith only [exp_one_lt_30_div_11, hx_gt]
      have h := Real.log_lt_log (Real.exp_pos 1) hlt; rwa [Real.log_exp] at h
    have hn1a_ge : x ≤ (n : ℝ) ^ (1 - a) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1, h1a])
    have hprod_gt1 : 1 < (n : ℝ) ^ (1 - a) * ((a - a') * Real.log (n : ℝ)) := by
      rw [ha_diff, hlog_n]
      have hsimp : β / (12 * (E + 1)) * (4 / β * Real.log x) =
          (1 / (3 * (E + 1))) * Real.log x := by
        field_simp [hβ0.ne', (by linarith only [hE] : E + 1 ≠ 0)]; ring
      rw [hsimp]
      have hstep1 : 1 < x * (1 / (3 * (E + 1))) := by
        rw [mul_one_div, one_lt_div (by linarith only [hE])]; exact h3E_lt_x
      have hstep2 : x * (1 / (3 * (E + 1))) ≤
          (n : ℝ) ^ (1 - a) * (1 / (3 * (E + 1)) * Real.log x) := by
        have ha : 1 / (3 * (E + 1)) ≤ 1 / (3 * (E + 1)) * Real.log x := by
          have := mul_le_mul_of_nonneg_left hlogx_gt1.le (by positivity : 0 ≤ 1 / (3 * (E + 1)))
          linarith only [this]
        exact le_trans (mul_le_mul_of_nonneg_left ha (by linarith only [hx_gt]))
          (mul_le_mul_of_nonneg_right hn1a_ge (by positivity))
      linarith only [hstep1, hstep2]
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

/-- Helper: pure real numeric inequalities for `theorem3_2A_sparse_synergy`. -/
lemma syn_sparse_numeric {n r : ℕ} (hr : 2 ≤ r) {ε β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hn1 : n1_syn r ε β ≤ (n : ℝ)) :
    let a : ℝ := 3 * β / (4 * (E_syn ε + 1))
    let a' : ℝ := 2 * β / (3 * (E_syn ε + 1))
    let p_0 : ℝ := (n : ℝ) ^ (-a)
    2 ≤ n ∧
    (0 : ℝ) < p_0 ∧
    (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ∧
    m0_g3_5 ε ≤ c_sub_syn r ε * p_0 ^ (E_syn ε + 1) * (n : ℝ) ∧
    (n : ℝ) ^ (1 - β) ≤ (39 / 80 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε *
      (c_sub_syn r ε * p_0 ^ (E_syn ε + 1) * (n : ℝ)) ∧
    (185000 * Real.log (40 / ε) / ε ^ 3) * Real.log (2 * (n : ℝ) + 1) ≤
      (39 / 40 : ℝ) * c1_syn ε * (c_sub_syn r ε * p_0 ^ (E_syn ε + 1) * (n : ℝ)) ∧
    (n : ℝ) ^ a' ≤ c_r_poly r ε * (8 : ℝ) ^ (-E_syn ε) * p_0 ^ (E_syn ε + 1) * (n : ℝ) := by
  intro a a' p_0
  have hr1 : 1 ≤ r := by omega
  have hL_ge1 : 1 ≤ L_syn r ε := L_syn_pos hr1 hε0 hε1
  set L : ℝ := L_eps ε
  have hL1 : 1 ≤ L := L_eps_ge_one hε0 hε1
  have hLpos : 0 < L := by linarith
  have hsqL1 : 1 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) hLpos.le, one_pow]; exact hL1
  have hL13 : 1 ≤ L ^ ((1 : ℝ) / 3) := Real.one_le_rpow hL1 (by norm_num)
  have hεL1 : ε * L ≤ 1 := ε_mul_L_eps_le_one hε0
  have hEsyn_ge : 500 ≤ E_syn ε := by unfold E_syn; rw [le_div_iff₀ hε0]; nlinarith
  have hlog40_gt : (3 : ℝ) < Real.log (40 / ε) := by
    have h := Real.log_le_log (by norm_num) (show (40 : ℝ) ≤ 40 / ε by rw [le_div_iff₀ hε0]; linarith)
    linarith [log_40_bounds.1]
  have hc1_pos : 0 < c1_syn ε := by unfold c1_syn; positivity
  have hc1_le1 : c1_syn ε ≤ 1 / 200000 := by
    unfold c1_syn
    have hε32 : ε ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hclb_pos : 0 < c_lb_syn r ε := by
    unfold c_lb_syn
    have : (0 : ℝ) < (L_syn r ε : ℝ) := by exact_mod_cast hL_ge1
    positivity
  have hclb_le1 : c_lb_syn r ε ≤ 1 := by
    unfold c_lb_syn; rw [div_le_one (by
      have : (0 : ℝ) < (L_syn r ε : ℝ) := by exact_mod_cast hL_ge1
      positivity)]
    have hLr : (1 : ℝ) ≤ (L_syn r ε : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hL_ge1)
    have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ E_syn ε := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  have hcsub_pos : 0 < c_sub_syn r ε := by unfold c_sub_syn; positivity
  have hcsub_le1 : c_sub_syn r ε ≤ 1 := by
    unfold c_sub_syn
    have h4 : (c1_syn ε) ^ 4 ≤ 1 := pow_le_one₀ hc1_pos.le (by linarith)
    nlinarith
  set M : ℝ := M_syn_sparse r ε β
  have hM_ge : (800000 : ℝ) ≤ M := by
    dsimp [M, M_syn_sparse]; rw [le_div_iff₀ (by positivity)]
    have hden : β * ε ^ 3 * c1_syn ε * (c_sub_syn r ε) ^ 2 ≤ 1 := by
      have h1 : β * ε ^ 3 ≤ 1 := mul_le_one₀ hβ1 (pow_nonneg hε0.le 3) (pow_le_one₀ hε0.le hε1)
      have h2 : c1_syn ε * (c_sub_syn r ε) ^ 2 ≤ 1 :=
        mul_le_one₀ (by linarith only [hc1_le1]) (sq_nonneg _) (pow_le_one₀ hcsub_pos.le hcsub_le1)
      rw [mul_assoc (β * ε ^ 3)]
      exact mul_le_one₀ h1 (by positivity) h2
    have hlog2 : (9 : ℝ) < (Real.log (40 / ε)) ^ 2 := by nlinarith
    nlinarith
  have hlog6M_gt : (10 : ℝ) < Real.log (6 * M) := by
    have h1 : (4800000 : ℝ) ≤ 6 * M := by linarith
    have h2 := Real.log_le_log (by norm_num) h1
    have h3 : (10 : ℝ) < Real.log 4800000 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have he10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he10]
      have ha : Real.exp 1 ^ 10 < (30 / 11 : ℝ) ^ 10 :=
        pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
      have hb : (30 / 11 : ℝ) ^ 10 < 4800000 := by norm_num
      linarith
    linarith
  set x0 : ℝ := 2 * M * Real.log (6 * M)
  have hx0_pos : 0 < x0 := by dsimp [x0]; positivity
  set x : ℝ := (n : ℝ) ^ (β / 4)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0_pos _) hn1
  have hx_ge : x0 ≤ x := by
    dsimp [x]
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0_pos _).le hn1 (by positivity : 0 ≤ β / 4)
    rw [← Real.rpow_mul hx0_pos.le, show 4 / β * (β / 4) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have h20M : 20 * M ≤ x := by dsimp [x0] at hx_ge; nlinarith
  have hx_gt_16m : (16000000 : ℝ) ≤ x := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    by_contra hlt; push Not at hlt
    linarith [Real.rpow_le_one hn_pos.le hlt.le (by positivity : 0 ≤ β / 4)]
  have hx_le_n : x ≤ (n : ℝ) := by
    calc x = (n : ℝ) ^ (β / 4) := rfl
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      _ = (n : ℝ) := Real.rpow_one _
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith only [hx_gt_16m, hx_le_n] : (2 : ℝ) ≤ (n : ℝ))
  have hlog_n : Real.log (n : ℝ) = (4 / β) * Real.log x := by
    dsimp [x]; rw [Real.log_rpow hn_pos]; field_simp
  have hp0_pos : 0 < p_0 := Real.rpow_pos_of_pos hn_pos _
  -- Exact potential p_0^(E_syn + 1) * n = n^(1 - 3β/4) ≥ x
  have hpot_eq : p_0 ^ (E_syn ε + 1) * (n : ℝ) = (n : ℝ) ^ (1 - 3 / 4 * β) := by
    dsimp [p_0]; rw [← Real.rpow_mul hn_pos.le]
    have hexp : -a * (E_syn ε + 1) = -(3 / 4 * β) := by dsimp [a]; field_simp [(by linarith : E_syn ε + 1 ≠ 0)]
    rw [hexp]
    conv_lhs => rw [show (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) =
      (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hpot_ge_x : x ≤ p_0 ^ (E_syn ε + 1) * (n : ℝ) := by
    rw [hpot_eq]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1])
  -- (1) Turan branch beats n^a'
  have hna'_le : (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) := by
    have h3E_lt_x : 3 * (E_syn ε + 1) < x := by
      have hL13_le : L ^ ((1 : ℝ) / 3) ≤ L := by
        calc L ^ ((1 : ℝ) / 3) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          _ = L := Real.rpow_one _
      have hE_ub : 3 * (E_syn ε + 1) ≤ 1503 * L / ε := by
        unfold E_syn
        change 3 * (500 * L ^ ((1 : ℝ) / 3) / ε + 1) ≤ 1503 * L / ε
        have h1 : 500 * L ^ ((1 : ℝ) / 3) / ε ≤ 500 * L / ε :=
          div_le_div_of_nonneg_right (by linarith only [hL13_le]) hε0.le
        have h2 : (1 : ℝ) ≤ L / ε := by rw [one_le_div hε0]; linarith only [hε1, hL1]
        have hsum : 3 * (500 * L / ε + L / ε) = 1503 * L / ε := by ring
        linarith only [h1, h2, hsum]
      have hL_lt : L < Real.log (40 / ε) := by
        dsimp [L]; unfold L_eps
        rw [show (40 / ε : ℝ) = 40 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
        linarith [log_40_bounds.1]
      have hM_gt : 1503 * L / ε < M := by
        dsimp [M, M_syn_sparse]
        rw [div_lt_div_iff₀ hε0 (by positivity)]
        have hden : β * ε ^ 2 * c1_syn ε * (c_sub_syn r ε) ^ 2 ≤ 1 := by
          have h1 : β * ε ^ 2 ≤ 1 := mul_le_one₀ hβ1 (sq_nonneg ε) (pow_le_one₀ hε0.le hε1)
          have h2 : c1_syn ε * (c_sub_syn r ε) ^ 2 ≤ 1 :=
            mul_le_one₀ (by linarith only [hc1_le1]) (sq_nonneg _) (pow_le_one₀ hcsub_pos.le hcsub_le1)
          rw [mul_assoc (β * ε ^ 2)]
          exact mul_le_one₀ h1 (by positivity) h2
        have hlogsq : L < (Real.log (40 / ε)) ^ 2 := by nlinarith only [hL_lt, hlog40_gt]
        have h1 : 1503 * L * (β * ε ^ 2 * c1_syn ε * (c_sub_syn r ε) ^ 2) <
            800000 * (Real.log (40 / ε)) ^ 2 := by
          have ha := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 1503 * L)
          linarith only [ha, hlogsq, hLpos]
        have hmul := mul_lt_mul_of_pos_right h1 hε0
        have hl : 1503 * L * (β * ε ^ 3 * c1_syn ε * (c_sub_syn r ε) ^ 2) =
            1503 * L * (β * ε ^ 2 * c1_syn ε * (c_sub_syn r ε) ^ 2) * ε := by ring
        linarith only [hmul, hl]
      linarith only [hE_ub, hM_gt, h20M, hM_ge]
    exact gate2_sparse_turan_step hβ0 hβ1 (by linarith only [hEsyn_ge]) hn_pos hn_ge1
      (by linarith only [hx_gt_16m]) h3E_lt_x
  -- (2) m_sub ≥ m0_g3_5 ε
  have hm0_ok : m0_g3_5 ε ≤ c_sub_syn r ε * p_0 ^ (E_syn ε + 1) * (n : ℝ) := by
    have hlog_ub : Real.log (2400 * L / ε) ≤ 10 * L := by
      rw [show 2400 * L / ε = 2400 * L * (1 / ε) by ring,
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hLpos.ne']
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
    have hL_lt : L < Real.log (40 / ε) := by
      dsimp [L]; unfold L_eps
      rw [show (40 / ε : ℝ) = 40 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
      linarith [log_40_bounds.1]
    have hdiv_le : 11520 * L ^ 2 / ε ≤ c_sub_syn r ε * M := by
      dsimp [M, M_syn_sparse]
      rw [mul_div_assoc', div_le_div_iff₀ hε0 (by positivity)]
      have hfac : β * ε ^ 2 * c1_syn ε * c_sub_syn r ε ≤ 1 := by
        have h1 : β * ε ^ 2 ≤ 1 := mul_le_one₀ hβ1 (sq_nonneg ε) (pow_le_one₀ hε0.le hε1)
        have h2 : c1_syn ε * c_sub_syn r ε ≤ 1 := mul_le_one₀ (by linarith only [hc1_le1]) hcsub_pos.le hcsub_le1
        rw [mul_assoc (β * ε ^ 2)]
        exact mul_le_one₀ h1 (by positivity) h2
      have hLsq : L ^ 2 ≤ (Real.log (40 / ε)) ^ 2 := pow_le_pow_left₀ hLpos.le hL_lt.le 2
      have h1 : 11520 * L ^ 2 * (β * ε ^ 2 * c1_syn ε * c_sub_syn r ε) ≤
          800000 * (Real.log (40 / ε)) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right h1 (mul_pos hε0 hcsub_pos).le
      have hl : 11520 * L ^ 2 * (β * ε ^ 3 * c1_syn ε * (c_sub_syn r ε) ^ 2) =
          11520 * L ^ 2 * (β * ε ^ 2 * c1_syn ε * c_sub_syn r ε) * (ε * c_sub_syn r ε) := by ring
      have hr : c_sub_syn r ε * (800000 * (Real.log (40 / ε)) ^ 2) * ε =
          800000 * (Real.log (40 / ε)) ^ 2 * (ε * c_sub_syn r ε) := by ring
      linarith only [hmul, hl, hr]
    have hmul_x := mul_le_mul_of_nonneg_left (le_trans (by linarith : M ≤ x) hpot_ge_x) hcsub_pos.le
    linarith only [hm0_ub, hdiv_le, hmul_x]
  -- (3) Spectral hypothesis
  have hΛ_ok : (n : ℝ) ^ (1 - β) ≤ (39 / 80 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε *
      (c_sub_syn r ε * p_0 ^ (E_syn ε + 1) * (n : ℝ)) := by
    have h1 : (n : ℝ) ^ (1 - β) * x = p_0 ^ (E_syn ε + 1) * (n : ℝ) := by
      rw [hpot_eq]; dsimp [x]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hge1 : 1 ≤ (39 / 80 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε * c_sub_syn r ε * x := by
      have hM_lb : (80 / 39 : ℝ) * (19200 * Real.log (40 / ε)) / (ε ^ 2 * c1_syn ε * c_sub_syn r ε) ≤ M := by
        dsimp [M, M_syn_sparse]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : β * ε * c_sub_syn r ε ≤ 1 :=
          mul_le_one₀ (mul_le_one₀ hβ1 hε0.le hε1) hcsub_pos.le hcsub_le1
        have hpos_fac : 0 < ε ^ 2 * c1_syn ε * c_sub_syn r ε * Real.log (40 / ε) := by positivity
        have hnum : (80 / 39 : ℝ) * 19200 * (β * ε * c_sub_syn r ε) ≤ 800000 * Real.log (40 / ε) := by
          linarith only [hfac, hlog40_gt]
        have hmul := mul_le_mul_of_nonneg_right hnum hpos_fac.le
        have hl : (80 / 39 : ℝ) * (19200 * Real.log (40 / ε)) * (β * ε ^ 3 * c1_syn ε * (c_sub_syn r ε) ^ 2) =
            (80 / 39 : ℝ) * 19200 * (β * ε * c_sub_syn r ε) * (ε ^ 2 * c1_syn ε * c_sub_syn r ε * Real.log (40 / ε)) := by ring
        have hr : 800000 * (Real.log (40 / ε)) ^ 2 * (ε ^ 2 * c1_syn ε * c_sub_syn r ε) =
            800000 * Real.log (40 / ε) * (ε ^ 2 * c1_syn ε * c_sub_syn r ε * Real.log (40 / ε)) := by ring
        linarith only [hmul, hl, hr]
      have h2 := le_trans hM_lb (by linarith only [h20M, hM_ge] : M ≤ x)
      have h3 := (div_le_iff₀ (by positivity)).mp h2
      have hlhs : (39 / 80 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε * c_sub_syn r ε * x =
          (x * (ε ^ 2 * c1_syn ε * c_sub_syn r ε)) / ((80 / 39 : ℝ) * (19200 * Real.log (40 / ε))) := by
        field_simp [(by linarith only [hlog40_gt] : Real.log (40 / ε) ≠ 0)]
      rw [hlhs, one_le_div (by positivity)]; exact h3
    have hmul := mul_le_mul_of_nonneg_left hge1 (Real.rpow_pos_of_pos hn_pos (1 - β)).le
    have hrhs : (n : ℝ) ^ (1 - β) * ((39 / 80 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) *
        c1_syn ε * c_sub_syn r ε * x) =
        (39 / 80 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε *
          (c_sub_syn r ε * ((n : ℝ) ^ (1 - β) * x)) := by ring
    rw [hrhs, h1] at hmul; linarith
  -- (4) Rounding hypothesis
  have hround_ok : (185000 * Real.log (40 / ε) / ε ^ 3) * Real.log (2 * (n : ℝ) + 1) ≤
      (39 / 40 : ℝ) * c1_syn ε * (c_sub_syn r ε * p_0 ^ (E_syn ε + 1) * (n : ℝ)) := by
    have hinv := claim_x_div_log_3x (by linarith only [hM_ge] : 1 ≤ M) hx_ge
    have hM_log : M * Real.log (3 * x) < x :=
      (lt_div_iff₀ (Real.log_pos (by linarith only [hx_gt_16m]))).mp hinv
    have hlog_2n : Real.log (2 * (n : ℝ) + 1) < (4 / β) * Real.log (3 * x) := by
      have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlt1 : Real.log (2 * (n : ℝ) + 1) < Real.log (3 * (n : ℝ)) :=
        Real.log_lt_log (by linarith only [hn2_r]) (by linarith only [hn2_r])
      have hmul3 : Real.log (3 * (n : ℝ)) = Real.log 3 + Real.log (n : ℝ) :=
        Real.log_mul (by norm_num) hn_pos.ne'
      have hmul3x : Real.log (3 * x) = Real.log 3 + Real.log x :=
        Real.log_mul (by norm_num) (by linarith only [hx_gt_16m])
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h4b : (1 : ℝ) < 4 / β := by rw [one_lt_div hβ0]; linarith only [hβ1]
      have h3_lt : Real.log 3 + (4 / β) * Real.log x < (4 / β) * (Real.log 3 + Real.log x) := by
        have := mul_lt_mul_of_pos_right h4b hlog3_pos; linarith only [this]
      rw [hmul3, hlog_n] at hlt1; rw [hmul3x]; linarith only [hlt1, h3_lt]
    have hcoef_le : (185000 * Real.log (40 / ε) / ε ^ 3) * (4 / β) ≤
        (39 / 40 : ℝ) * c1_syn ε * c_sub_syn r ε * M := by
      dsimp [M, M_syn_sparse]
      have hrhs : (39 / 40 : ℝ) * c1_syn ε * c_sub_syn r ε *
          (800000 * (Real.log (40 / ε)) ^ 2 / (β * ε ^ 3 * c1_syn ε * (c_sub_syn r ε) ^ 2)) =
          (780000 * (Real.log (40 / ε)) ^ 2 / c_sub_syn r ε) / (β * ε ^ 3) := by
        field_simp [hβ0.ne', hε0.ne', hc1_pos.ne', hcsub_pos.ne']; ring
      have hlhs : (185000 * Real.log (40 / ε) / ε ^ 3) * (4 / β) =
          (740000 * Real.log (40 / ε)) / (β * ε ^ 3) := by ring
      rw [hrhs, hlhs]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [le_div_iff₀ hcsub_pos]; nlinarith only [hcsub_le1, hcsub_pos, hlog40_gt]
    have h1 := mul_lt_mul_of_pos_left hlog_2n (by positivity : 0 < 185000 * Real.log (40 / ε) / ε ^ 3)
    have h2 := mul_le_mul_of_nonneg_right hcoef_le (Real.log_pos (show (1 : ℝ) < 3 * x by linarith only [hx_gt_16m])).le
    have h3 := mul_lt_mul_of_pos_left hM_log (by positivity : 0 < (39 / 40 : ℝ) * c1_syn ε * c_sub_syn r ε)
    have h4 := mul_le_mul_of_nonneg_left hpot_ge_x (by positivity : 0 ≤ (39 / 40 : ℝ) * c1_syn ε * c_sub_syn r ε)
    have heq1 : 185000 * Real.log (40 / ε) / ε ^ 3 * (4 / β * Real.log (3 * x)) =
        185000 * Real.log (40 / ε) / ε ^ 3 * (4 / β) * Real.log (3 * x) := by ring
    have heq2 : (39 / 40 : ℝ) * c1_syn ε * c_sub_syn r ε * M * Real.log (3 * x) =
        (39 / 40 : ℝ) * c1_syn ε * c_sub_syn r ε * (M * Real.log (3 * x)) := by ring
    have heq3 : (39 / 40 : ℝ) * c1_syn ε * c_sub_syn r ε * (p_0 ^ (E_syn ε + 1) * (n : ℝ)) =
        (39 / 40 : ℝ) * c1_syn ε * (c_sub_syn r ε * p_0 ^ (E_syn ε + 1) * (n : ℝ)) := by ring
    linarith only [h1, h2, h3, h4, heq1, heq2, heq3]
  -- (5) Dense branch beats n^a'
  have hbeat : (n : ℝ) ^ a' ≤ c_r_poly r ε * (8 : ℝ) ^ (-E_syn ε) * p_0 ^ (E_syn ε + 1) * (n : ℝ) := by
    rw [c_r_poly_mul_eight_eq, mul_assoc (ε / (92 * Real.log (40 / ε)) * c_sub_syn r ε), hpot_eq]
    have ha'_le : a' ≤ 1 / 750 := by
      dsimp [a']; rw [div_le_div_iff₀ (by linarith only [hEsyn_ge]) (by norm_num)]; linarith only [hβ1, hEsyn_ge]
    have hexp_ge : (1 / 8 : ℝ) ≤ 1 - 3 / 4 * β - a' := by linarith only [hβ1, ha'_le]
    have hsq_x : Real.sqrt x ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := by
      have hx_le_n14 : x ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1])
      calc Real.sqrt x ≤ Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt hx_le_n14
        _ = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        _ = (n : ℝ) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge
    have hsq_ge : 92 * Real.log (40 / ε) / (ε * c_sub_syn r ε) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) (by linarith only [hx_gt_16m]), div_pow, mul_pow, mul_pow]
      have hM_ge_sq : 92 ^ 2 * (Real.log (40 / ε)) ^ 2 / (ε ^ 2 * (c_sub_syn r ε) ^ 2) ≤ M := by
        dsimp [M, M_syn_sparse]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : β * ε * c1_syn ε ≤ 1 :=
          mul_le_one₀ (mul_le_one₀ hβ1 hε0.le hε1) hc1_pos.le (by linarith only [hc1_le1])
        have hpos_fac : 0 < (Real.log (40 / ε)) ^ 2 * ε ^ 2 * (c_sub_syn r ε) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right
          (show 92 ^ 2 * (β * ε * c1_syn ε) ≤ 800000 by linarith only [hfac]) hpos_fac.le
        have hl : 92 ^ 2 * (Real.log (40 / ε)) ^ 2 * (β * ε ^ 3 * c1_syn ε * (c_sub_syn r ε) ^ 2) =
            92 ^ 2 * (β * ε * c1_syn ε) * ((Real.log (40 / ε)) ^ 2 * ε ^ 2 * (c_sub_syn r ε) ^ 2) := by ring
        have hr : 800000 * (Real.log (40 / ε)) ^ 2 * (ε ^ 2 * (c_sub_syn r ε) ^ 2) =
            800000 * ((Real.log (40 / ε)) ^ 2 * ε ^ 2 * (c_sub_syn r ε) ^ 2) := by ring
        linarith only [hmul, hl, hr]
      linarith only [hM_ge_sq, h20M, hM_ge]
    have hmul := mul_le_mul_of_nonneg_right (le_trans hsq_ge hsq_x) (Real.rpow_pos_of_pos hn_pos a').le
    rw [← Real.rpow_add hn_pos, show 1 - 3 / 4 * β - a' + a' = 1 - 3 / 4 * β by ring] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul
      (by positivity : 0 ≤ ε / (92 * Real.log (40 / ε)) * c_sub_syn r ε)
    have hcancel : ε / (92 * Real.log (40 / ε)) * c_sub_syn r ε *
        (92 * Real.log (40 / ε) / (ε * c_sub_syn r ε) * (n : ℝ) ^ a') = (n : ℝ) ^ a' := by
      field_simp [hε0.ne', (by linarith only [hlog40_gt] : 0 < Real.log (40 / ε)).ne', hcsub_pos.ne']
    linarith only [hmul2, hcancel]
  exact ⟨hn2, hp0_pos, hna'_le, hm0_ok, hΛ_ok, hround_ok, hbeat⟩

/-- **Theorem 3(2A.2) (Primary Synergy `r`-Independent Sparse Bound):**
Under `EigenvalueLe (adjMat G) r (n^{1-β})` (`r ≥ 2`), for all `n ≥ n1_syn r ε β`:
`f(G, 1 + ε) ≥ n^{2 β / (3 (E_syn ε + 1))}`! -/
theorem theorem3_2A_sparse_synergy {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 2 ≤ r) {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlam : EigenvalueLe (adjMat G) r ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_syn r ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (2 * β / (3 * (E_syn ε + 1))) ≤ (R.card : ℝ) := by
  rcases syn_sparse_numeric hr hε0 hε1 hβ0 hβ1 hn1 with
    ⟨hn2, hp0_pos, hna'_le, hm0_ok, hΛ_ok, hround_ok, hbeat⟩
  set a : ℝ := 3 * β / (4 * (E_syn ε + 1))
  set p_0 : ℝ := (n : ℝ) ^ (-a)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hsparse : combDensity G Finset.univ < p_0
  · rcases turan_indep_set G hn2 with ⟨I, hI_ind, hI_turan⟩
    have hd0 := combDensity_nonneg G Finset.univ (by simpa using hn2)
    have hden_pos : 0 < ((n : ℝ) - 1) * combDensity G Finset.univ + 1 := by
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith only [hn2r, hd0]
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
    rcases theorem3_2A_dense_synergy G hn2 hr hε0 hε1 hp0_pos (Real.rpow_pos_of_pos hn_pos _).le
        hlam hsparse hm0_ok hΛ_ok hround_ok with ⟨R, hR_reg, _, hR_card, _⟩
    exact ⟨R, hR_reg, by linarith only [hR_card, hbeat]⟩

/-- Centered Corollary of Theorem 3(2A) (`r ↦ r + 1`, identical `p`- and `n`-exponents!). -/
theorem theorem3_2A_dense_synergy_centered {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hr : 1 ≤ r) {ε p Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p) (hΛ0 : 0 ≤ Λ)
    (hlam : CenteredEigenvalueLe (adjMat G) r Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm_sub_ge : m0_g3_5 ε ≤ c_sub_syn (r + 1) ε * p ^ (E_syn ε + 1) * (n : ℝ))
    (hΛ : Λ ≤ (39 / 80 : ℝ) * (ε ^ 2 / (19200 * Real.log (40 / ε))) * c1_syn ε *
      (c_sub_syn (r + 1) ε * p ^ (E_syn ε + 1) * (n : ℝ)))
    (hround : (185000 * Real.log (40 / ε) / ε ^ 3) * Real.log (2 * (n : ℝ) + 1) ≤
      (39 / 40 : ℝ) * c1_syn ε * (c_sub_syn (r + 1) ε * p ^ (E_syn ε + 1) * (n : ℝ))) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      c_r_poly (r + 1) ε * (8 : ℝ) ^ (-E_syn ε) * p ^ (E_syn ε + 1) * (n : ℝ) < (R.card : ℝ) ∧
      (p ≤ 1 / 2 → c_r_poly (r + 1) ε * p ^ (4 * E_syn ε + 1) * (n : ℝ) < (R.card : ℝ)) :=
  theorem3_2A_dense_synergy G hn (by omega) hε0 hε1 hp0 hΛ0
    (centeredEigenvalueLe_to_eigenvalueLe (adjMat G) r Λ hlam) hdG hm_sub_ge hΛ hround

theorem theorem3_2A_sparse_synergy_centered {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 1 ≤ r) {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlam : CenteredEigenvalueLe (adjMat G) r ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_syn (r + 1) ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (2 * β / (3 * (E_syn ε + 1))) ≤ (R.card : ℝ) :=
  theorem3_2A_sparse_synergy G (by omega) hε0 hε1 hβ0 hβ1
    (centeredEigenvalueLe_to_eigenvalueLe (adjMat G) r _ hlam) hn1

/-! ### Part 5B: Theorem 3(2B) — Standalone Gate 2 Bound (`F3` + `Gate 1` Only) -/

/-- Standalone Gate 2 exponent `E_2(ε) = max(2 C_sp(ε), 440 / ε)`. -/
noncomputable def E2_standalone (ε : ℝ) : ℝ :=
  max (2 * C_sp ε) (440 / ε)

/-- Standalone Gate 2 single-box threshold `c_1(ε) = ε^{3/2} / 280000`. -/
noncomputable def c1_standalone (ε : ℝ) : ℝ :=
  ε ^ ((3 : ℝ) / 2) / 280000

/-- Standalone Gate 2 grid resolution `L(r, ε) = ⌈210000 r ε^{-3/2}⌉₊`. -/
noncomputable def L_standalone (r : ℕ) (ε : ℝ) : ℕ :=
  ⌈210000 * (r : ℝ) * ε ^ (-(3 : ℝ) / 2)⌉₊

/-- Standalone Gate 2 constants `c_lb`, `c_sub`, `c_r`. -/
noncomputable def c_lb_standalone (r : ℕ) (ε : ℝ) : ℝ :=
  1 / (10 * ((L_standalone r ε : ℝ) ^ r) ^ 2 * (8 : ℝ) ^ (E2_standalone ε))

noncomputable def c_sub_standalone (r : ℕ) (ε : ℝ) : ℝ :=
  (1 / 9 : ℝ) * (c1_standalone ε) ^ (2 * C_sp ε) * c_lb_standalone r ε

noncomputable def c_r_standalone (r : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt ε / 10 * c_sub_standalone r ε

/-- Standalone Gate 2 sparse threshold `n_1(r, ε, β)`. -/
noncomputable def M_standalone_sparse (r : ℕ) (ε β : ℝ) : ℝ :=
  16000 / (β * ε ^ ((5 : ℝ) / 2) * c1_standalone ε * (c_sub_standalone r ε) ^ 2)

noncomputable def n1_standalone (r : ℕ) (ε β : ℝ) : ℝ :=
  (2 * M_standalone_sparse r ε β * Real.log (6 * M_standalone_sparse r ε β)) ^ (4 / β)

lemma L_standalone_pos {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ L_standalone r ε := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hεneg : (1 : ℝ) ≤ ε ^ (-(3 : ℝ) / 2) := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hε0.le, one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)]
    exact Real.rpow_le_one hε0.le hε1 (by norm_num)
  unfold L_standalone
  exact_mod_cast (le_trans (by nlinarith : (1 : ℝ) ≤ 210000 * (r : ℝ) * ε ^ (-(3 : ℝ) / 2)) (Nat.le_ceil _))

lemma log_17_gt_283 : (2.83 : ℝ) < Real.log 17 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have he1 : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have he3 : Real.exp 3 < (27183 / 10000 : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
  have h17_lb : (1034 / 1000 : ℝ) ^ 5 ≤ Real.exp (17 / 100 : ℝ) := by
    have hstep : (1034 / 1000 : ℝ) ≤ Real.exp (34 / 1000 : ℝ) := by
      have := Real.add_one_le_exp (34 / 1000 : ℝ); linarith
    have hpow := pow_le_pow_left₀ (by norm_num) hstep 5
    rw [← Real.exp_nat_mul] at hpow
    rwa [show ((5 : ℕ) : ℝ) * (34 / 1000 : ℝ) = 17 / 100 by norm_num] at hpow
  have hdiv : Real.exp (2.83 : ℝ) = Real.exp 3 / Real.exp (17 / 100 : ℝ) := by
    rw [← Real.exp_sub]; congr 1; norm_num
  rw [hdiv, div_lt_iff₀ (Real.exp_pos _)]
  have hnum : (27183 / 10000 : ℝ) ^ 3 < 17 * (1034 / 1000 : ℝ) ^ 5 := by norm_num
  linarith

lemma E2_standalone_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    E2_standalone ε < 156 * Real.log (17 / Real.sqrt ε) / ε := by
  have hC := C_sp_bounds hε0 hε1
  have hsqε : Real.sqrt ε ≤ 1 := by
    calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
      _ = 1 := Real.sqrt_one
  have hlog17 : (2.83 : ℝ) < Real.log (17 / Real.sqrt ε) := by
    have h1 : (17 : ℝ) ≤ 17 / Real.sqrt ε := by rw [le_div_iff₀ (Real.sqrt_pos.mpr hε0)]; linarith
    have h2 := Real.log_le_log (by norm_num) h1
    linarith [log_17_gt_283]
  unfold E2_standalone
  refine max_lt ?_ ?_
  · have hpos : 0 < Real.log (17 / Real.sqrt ε) / ε := by positivity
    have h88 : 2 * (44 * Real.log (17 / Real.sqrt ε) / ε) = 88 * (Real.log (17 / Real.sqrt ε) / ε) := by ring
    have h156 : 156 * Real.log (17 / Real.sqrt ε) / ε = 156 * (Real.log (17 / Real.sqrt ε) / ε) := by ring
    linarith only [hC.2, hpos, h88, h156]
  · exact div_lt_div_of_pos_right (by linarith) hε0

/-- Numeric spectral-cap clearances for Theorem 3(2B) Subcase 1 (`F3`) and Subcase 2 (`F3`). -/
lemma standalone_spectral_clearances {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / ((L_standalone r ε : ℝ) ^ 2 * c1_standalone ε) ≤
      (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2)) ∧
    ((1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε +
      48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2 +
      67.4 * c1_standalone ε + 13.14 * (1.36 / (E2_standalone ε) ^ ((3 : ℝ) / 2)) ≤
      (1 / 340 : ℝ) * ε ^ ((3 : ℝ) / 2)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hε32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  have hε32_le1 : ε ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  have hL_ge : 210000 * (r : ℝ) * ε ^ (-(3 : ℝ) / 2) ≤ (L_standalone r ε : ℝ) := Nat.le_ceil _
  have hLsq_ge : 44100000000 * (r : ℝ) ^ 2 * (ε ^ 3)⁻¹ ≤ (L_standalone r ε : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hL_ge 2
    have hεp : (ε ^ (-(3 : ℝ) / 2)) ^ 2 = (ε ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε0.le,
          show -(3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hε0.le, Real.rpow_natCast]
    rw [mul_pow, mul_pow, hεp] at hsq; linarith
  have hc1_pos : 0 < c1_standalone ε := by unfold c1_standalone; positivity
  -- Part 1: Subcase 1 cap
  have hpart1 : 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / ((L_standalone r ε : ℝ) ^ 2 * c1_standalone ε) ≤
      (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) := by
    have hprod_ge : 157500 * (r : ℝ) ^ 2 / ε ^ ((3 : ℝ) / 2) ≤ (L_standalone r ε : ℝ) ^ 2 * c1_standalone ε := by
      have hmul := mul_le_mul_of_nonneg_right hLsq_ge hc1_pos.le
      have hε_sq : ε ^ ((3 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2) = ε ^ 3 := by
        rw [← Real.rpow_add hε0, show (3 : ℝ) / 2 + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hlhs : 44100000000 * (r : ℝ) ^ 2 * (ε ^ 3)⁻¹ * c1_standalone ε =
          157500 * (r : ℝ) ^ 2 / ε ^ ((3 : ℝ) / 2) := by
        unfold c1_standalone; rw [← hε_sq]
        field_simp [hε32_pos.ne']; ring
      linarith
    have hstep1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2)
      (by positivity) hprod_ge
    have hrew : 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (157500 * (r : ℝ) ^ 2 / ε ^ ((3 : ℝ) / 2)) =
        (48 * 4.25 * (40 / 39 : ℝ) / 157500) * ε ^ ((3 : ℝ) / 2) := by
      field_simp [hr_pos.ne', hε32_pos.ne']
    have hnum : 48 * 4.25 * (40 / 39 : ℝ) / 157500 ≤ 1 / 680 := by norm_num
    nlinarith
  -- Part 2: Subcase 2 cap
  have hterm1 : (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε ≤ 0.000001 * ε ^ ((3 : ℝ) / 2) := by
    have hc1_le : c1_standalone ε ≤ 1 / 280000 := by unfold c1_standalone; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    nlinarith
  have hterm2 : 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2 ≤
      0.000001 * ε ^ ((3 : ℝ) / 2) := by
    have hstep := div_le_div_of_nonneg_left (by positivity : 0 ≤ 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2)
      (by positivity) hLsq_ge
    have hrew : 48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (44100000000 * (r : ℝ) ^ 2 * (ε ^ 3)⁻¹) =
        (48 * 4.25 * (40 / 39 : ℝ) / 44100000000) * ε ^ 3 := by
      field_simp [hr_pos.ne', hε0.ne']
    have hε3_le : ε ^ 3 ≤ ε ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast ε 3]
      exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
    have hnum : 48 * 4.25 * (40 / 39 : ℝ) / 44100000000 ≤ 0.000001 := by norm_num
    nlinarith
  have hterm3 : 67.4 * c1_standalone ε ≤ 0.000241 * ε ^ ((3 : ℝ) / 2) := by
    unfold c1_standalone; nlinarith
  have hterm4 : 13.14 * (1.36 / (E2_standalone ε) ^ ((3 : ℝ) / 2)) ≤ 0.001937 * ε ^ ((3 : ℝ) / 2) := by
    have hE2_ge : 440 / ε ≤ E2_standalone ε := le_max_right _ _
    have hpow_ge : (440 / ε) ^ ((3 : ℝ) / 2) ≤ (E2_standalone ε) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hE2_ge (by norm_num)
    have hstep := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1.36)
      (Real.rpow_pos_of_pos (by positivity) _) hpow_ge
    have hrew : 1.36 / (440 / ε) ^ ((3 : ℝ) / 2) = (1.36 / (440 : ℝ) ^ ((3 : ℝ) / 2)) * ε ^ ((3 : ℝ) / 2) := by
      rw [Real.div_rpow (by norm_num) hε0.le, div_div_eq_mul_div]; ring
    have h440_lo : (9226.8 : ℝ) < (440 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      have hsq : (20.97 : ℝ) < Real.sqrt 440 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hnum : 13.14 * (1.36 / (440 : ℝ) ^ ((3 : ℝ) / 2)) ≤ 0.001937 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hnum hε32_pos.le
    rw [hrew] at hstep
    linarith [mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 13.14)]
  exact ⟨hpart1, by linarith⟩

/-- Helper (Subcase 1 of Theorem 3(2B)): single-box extraction via `Lemma G2.3` + `F3` Core. -/
lemma standalone_subcase1_extract {n r m'' : ℕ} (hm''_le_n : m'' ≤ n)
    (G'' : SimpleGraph (Fin m'')) [DecidableRel G''.Adj]
    (A' B' : Finset (Fin m'')) (hdisj : Disjoint A' B') (hunion : A' ∪ B' = Finset.univ)
    {ε Λ m_lb m_sub : ℝ} (hr1 : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hp''_pos : 0 < combDensity G'' Finset.univ)
    (hac'' : HasAllScaleCap G'' Finset.univ (E2_standalone ε))
    (hm_sub_eq : m_sub = (1 / 9 : ℝ) * (c1_standalone ε) ^ (2 * C_sp ε) * m_lb)
    (hm_sub_ge : m0_F3 ε ≤ m_sub)
    (hm''_ge_lb : m_lb ≤ (m'' : ℝ))
    (hm''p''_ge_lb : m_lb ≤ combDensity G'' Finset.univ * (m'' : ℝ))
    (hΛ : Λ ≤ (39 / 27200 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε * m_sub)
    (hround : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      (39 / 40 : ℝ) * c1_standalone ε * m_sub)
    (hbox_single : ∀ T : Finset (Fin m''), (T ⊆ A' ∨ T ⊆ B') →
      CenteredSpectralCap (adjMat (inducedFinGraph G'' T))
        (Λ + (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) *
          combDensity G'' Finset.univ * (T.card : ℝ)))
    (hnot_sub2 : ¬ ((1 / 3 : ℝ) ≤ (A'.card : ℝ) / (m'' : ℝ) ∧
        (A'.card : ℝ) / (m'' : ℝ) ≤ 2 / 3 ∧
        combDensity G'' A' < c1_standalone ε * combDensity G'' Finset.univ ∧
        combDensity G'' B' < c1_standalone ε * combDensity G'' Finset.univ)) :
    ∃ R'' : Finset (Fin m''),
      IsNearlyRegular G'' R'' (1 + ε) ∧
      HasPosMinDeg G'' R'' ∧
      (1 / 10 : ℝ) * Real.sqrt ε * m_sub < (R''.card : ℝ) := by
  have hE2_ge440 : 440 ≤ E2_standalone ε := by
    have h1 : (440 : ℝ) ≤ 440 / ε := by rw [le_div_iff₀ hε0]; linarith only [hε1]
    exact le_trans h1 (le_max_right _ _)
  have hE2_ge2C : 2 * C_sp ε ≤ E2_standalone ε := le_max_left _ _
  have hC_pos : 0 < C_sp ε := lt_trans (by positivity) (C_sp_bounds hε0 hε1).1
  have hc1_pos : 0 < c1_standalone ε := by unfold c1_standalone; positivity
  have hc1_le : c1_standalone ε ≤ 0.001 := by
    unfold c1_standalone
    have hε32 : ε ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
    rw [div_le_iff₀ (by norm_num)]; linarith only [hε32]
  have hm0_gt : (4462 : ℝ) < m0_F3 ε := m0_F3_gt_4462 hε0 hε1
  have hm_sub_lt_lb : m_sub < m_lb := by
    have hc_le : (c1_standalone ε) ^ (2 * C_sp ε) ≤ 1 :=
      Real.rpow_le_one hc1_pos.le (by linarith only [hc1_le]) (by positivity)
    have hlb_pos : 0 < m_lb := by
      have : 0 < m_sub := lt_of_lt_of_le (by linarith only [hm0_gt]) hm_sub_ge
      rw [hm_sub_eq] at this; exact pos_of_mul_pos_right this (by positivity)
    rw [hm_sub_eq]; nlinarith only [hc_le, hlb_pos, Real.rpow_pos_of_pos hc1_pos (2 * C_sp ε)]
  have hm''_gt_4462 : (4462 : ℝ) < (m'' : ℝ) := by linarith only [hm0_gt, hm_sub_ge, hm_sub_lt_lb, hm''_ge_lb]
  have hclear := standalone_spectral_clearances hr1 hε0 hε1
  set γ : ℝ := (A'.card : ℝ) / (m'' : ℝ)
  have hQ_ex : ∃ Q : Finset (Fin m''), (Q ⊆ A' ∨ Q ⊆ B') ∧
      (1 / 3 : ℝ) * (m'' : ℝ) ≤ (Q.card : ℝ) ∧
      c1_standalone ε * combDensity G'' Finset.univ ≤ combDensity G'' Q := by
    have hcard_sum : A'.card + B'.card = m'' := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hcard_r : (A'.card : ℝ) + (B'.card : ℝ) = (m'' : ℝ) := by exact_mod_cast hcard_sum
    by_cases hγ1 : γ < 1 / 3
    · have hB_ge : (2 / 3 : ℝ) * (m'' : ℝ) ≤ (B'.card : ℝ) := by
        have hA_lt : (A'.card : ℝ) < (1 / 3 : ℝ) * (m'' : ℝ) := (div_lt_iff₀ (by linarith only [hm''_gt_4462])).mp hγ1
        linarith only [hcard_r, hA_lt]
      have hdB := lemma_g2_3_subcase1a_density hm''_gt_4462 G'' (by linarith only [hE2_ge440]) hp''_pos hac'' B' hB_ge
      exact ⟨B', Or.inr subset_rfl, by linarith only [hB_ge, hm''_gt_4462], by nlinarith only [hdB, hc1_le, hp''_pos]⟩
    · push Not at hγ1
      by_cases hγ2 : 2 / 3 < γ
      · have hA_ge : (2 / 3 : ℝ) * (m'' : ℝ) ≤ (A'.card : ℝ) :=
          ((lt_div_iff₀ (by linarith only [hm''_gt_4462])).mp hγ2).le
        have hdA := lemma_g2_3_subcase1a_density hm''_gt_4462 G'' (by linarith only [hE2_ge440]) hp''_pos hac'' A' hA_ge
        exact ⟨A', Or.inl subset_rfl, by linarith only [hA_ge, hm''_gt_4462], by nlinarith only [hdA, hc1_le, hp''_pos]⟩
      · push Not at hγ2
        have hA_ge : (1 / 3 : ℝ) * (m'' : ℝ) ≤ (A'.card : ℝ) := (le_div_iff₀ (by linarith only [hm''_gt_4462])).mp hγ1
        have hB_ge : (1 / 3 : ℝ) * (m'' : ℝ) ≤ (B'.card : ℝ) := by
          have hA_le : (A'.card : ℝ) ≤ (2 / 3 : ℝ) * (m'' : ℝ) := (div_le_iff₀ (by linarith only [hm''_gt_4462])).mp hγ2
          linarith only [hcard_r, hA_le]
        by_cases hdA : c1_standalone ε * combDensity G'' Finset.univ ≤ combDensity G'' A'
        · exact ⟨A', Or.inl subset_rfl, hA_ge, hdA⟩
        · push Not at hdA
          have hdB : c1_standalone ε * combDensity G'' Finset.univ ≤ combDensity G'' B' := by
            by_contra hlt; push Not at hlt
            exact hnot_sub2 ⟨hγ1, hγ2, hdA, hlt⟩
          exact ⟨B', Or.inr subset_rfl, hB_ge, hdB⟩
  rcases hQ_ex with ⟨Q, hQ_side, hQ_size, hQ_dens⟩
  set γ_0 : ℝ := 1 / (12 * Real.sqrt 2) * Real.sqrt ε
  have hγ0_pos : 0 < γ_0 := by dsimp [γ_0]; positivity
  have hγ0_lt1 : γ_0 < 1 := by
    dsimp [γ_0]
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqε : Real.sqrt ε ≤ 1 := by
      calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
        _ = 1 := Real.sqrt_one
    rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith only [hsq2, hsqε]
  have hEtgt_eq : Real.log (1 / γ_0) / Real.log (1 + 3 / 128 * ε) = C_sp ε := by
    unfold C_sp; congr 2; dsimp [γ_0]; field_simp
  have hm_sub_le_arg : m_sub ≤ (1 / 9 : ℝ) * (c1_standalone ε) ^ (2 * (Real.log (1 / γ_0) / Real.log (1 + 3 / 128 * ε))) * (m'' : ℝ) := by
    rw [hEtgt_eq, hm_sub_eq]
    exact mul_le_mul_of_nonneg_left hm''_ge_lb (by positivity)
  have h2g_le : 2 / γ_0 ≤ m_sub := by
    have hsq2_hi : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2g : 2 / γ_0 = 24 * Real.sqrt 2 / Real.sqrt ε := by dsimp [γ_0]; field_simp; ring
    have hsqε : ε ≤ Real.sqrt ε := by
      have hsq := Real.sq_sqrt hε0.le
      have hle1 : Real.sqrt ε ≤ 1 := by
        calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
          _ = 1 := Real.sqrt_one
      nlinarith only [hsq, hle1, Real.sqrt_nonneg ε]
    have h1 : 24 * Real.sqrt 2 / Real.sqrt ε ≤ 34 / ε := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hε0) hε0]; nlinarith only [hsq2_hi, hsqε, hε0]
    have h2 : 34 / ε ≤ m0_F3 ε := by
      unfold m0_F3
      have hlog : (1 : ℝ) ≤ Real.log (175 / ε) := by
        have := Real.log_le_log (by norm_num) (show (175 : ℝ) ≤ 175 / ε by rw [le_div_iff₀ hε0]; linarith only [hε1])
        linarith [log_175_gt_439_div_85]
      have h34 : 34 / ε ≤ 864 / ε := div_le_div_of_nonneg_right (by norm_num) hε0.le
      nlinarith only [hlog, h34, div_pos (by norm_num : (0 : ℝ) < 864) hε0]
    rw [h2g]; linarith only [h1, h2, hm_sub_ge]
  rcases lemma_g2_3_single_box_di_termination G'' hγ0_pos hγ0_lt1 (by positivity) hc1_pos
      (by linarith only [hc1_le]) hp''_pos hac'' (by rw [hEtgt_eq]; exact hE2_ge2C) Q hQ_size hQ_dens
      (by linarith only [hm0_gt, hm_sub_ge, hm_sub_le_arg]) (le_trans h2g_le hm_sub_le_arg) with
    ⟨T, hTQ, hT_sub, hT40, hT_dens, hT_prod, hT_cap⟩
  have hT_sub_m_sub : m_sub ≤ (T.card : ℝ) := le_trans hm_sub_le_arg hT_sub
  have hT_side : T ⊆ A' ∨ T ⊆ B' := hQ_side.imp (hTQ.trans ·) (hTQ.trans ·)
  let G_T := inducedFinGraph G'' T
  have hT_le_n : T.card ≤ n := le_trans (by have := Finset.card_le_univ T; rwa [Fintype.card_fin] at this) hm''_le_n
  have hpT_eq : combDensity G_T Finset.univ = combDensity G'' T := combDensity_inducedFinGraph G'' T
  have hpT_pos : 0 < combDensity G_T Finset.univ := by rw [hpT_eq]; exact lt_of_lt_of_le (by positivity) hT_dens
  have hT_prod' : (39 / 40 : ℝ) * c1_standalone ε * m_sub ≤ ((T.card : ℝ) - 1) * combDensity G_T Finset.univ := by
    rw [hpT_eq]
    have h1 : (39 / 40 : ℝ) * c1_standalone ε * m_sub ≤
        (39 / 40 : ℝ) * c1_standalone ε * ((1 / 9 : ℝ) * (c1_standalone ε) ^ (2 * (Real.log (1 / γ_0) / Real.log (1 + 3 / 128 * ε))) * (m'' : ℝ)) *
          combDensity G'' Finset.univ := by
      rw [hEtgt_eq, hm_sub_eq]
      have hmul := mul_le_mul_of_nonneg_left hm''p''_ge_lb
        (by positivity : 0 ≤ (39 / 40 : ℝ) * c1_standalone ε * ((1 / 9 : ℝ) * (c1_standalone ε) ^ (2 * C_sp ε)))
      have hl : (39 / 40 : ℝ) * c1_standalone ε * ((1 / 9 : ℝ) * (c1_standalone ε) ^ (2 * C_sp ε)) * m_lb =
          (39 / 40 : ℝ) * c1_standalone ε * ((1 / 9 : ℝ) * (c1_standalone ε) ^ (2 * C_sp ε) * m_lb) := by ring
      have hr : (39 / 40 : ℝ) * c1_standalone ε * ((1 / 9 : ℝ) * (c1_standalone ε) ^ (2 * C_sp ε)) *
          (combDensity G'' Finset.univ * (m'' : ℝ)) =
          (39 / 40 : ℝ) * c1_standalone ε * ((1 / 9 : ℝ) * (c1_standalone ε) ^ (2 * C_sp ε) * (m'' : ℝ)) *
            combDensity G'' Finset.univ := by ring
      linarith only [hmul, hl, hr]
    exact le_trans h1 hT_prod
  have hspec_T_raw := hbox_single T hT_side
  have hspec_T : CenteredSpectralCap (adjMat G_T)
      ((1 / 340 : ℝ) * ε ^ ((3 : ℝ) / 2) * (((T.card : ℝ) - 1) * combDensity G_T Finset.univ)) := by
    refine ⟨mul_nonneg (by positivity) (mul_nonneg
      (by
        have hT40r : (40 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT40
        linarith only [hT40r])
      hpT_pos.le), fun x hx => ?_⟩
    have h1 := hspec_T_raw.2 x hx
    have hcap_le : Λ + (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) *
        combDensity G'' Finset.univ * (T.card : ℝ) ≤
        (1 / 340 : ℝ) * ε ^ ((3 : ℝ) / 2) * (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by
      have ha : Λ ≤ (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) *
          (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by
        have hmul := mul_le_mul_of_nonneg_left hT_prod'
          (by positivity : 0 ≤ (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2))
        have hl : (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) * ((39 / 40 : ℝ) * c1_standalone ε * m_sub) =
            (39 / 27200 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε * m_sub := by ring
        linarith only [hΛ, hmul, hl]
      have hb : (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) *
          combDensity G'' Finset.univ * (T.card : ℝ) ≤
          (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) *
            (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by
        have hT40r : (40 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT40
        have hm1 : (T.card : ℝ) ≤ (40 / 39 : ℝ) * ((T.card : ℝ) - 1) := by linarith only [hT40r]
        have hp_rel : combDensity G'' Finset.univ ≤ combDensity G_T Finset.univ / c1_standalone ε := by
          rw [le_div_iff₀ hc1_pos, hpT_eq]; linarith only [hT_dens]
        have hprod_rel : combDensity G'' Finset.univ * (T.card : ℝ) ≤
            ((40 / 39 : ℝ) / c1_standalone ε) * (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by
          have hmul := mul_le_mul hp_rel hm1 (Nat.cast_nonneg T.card) (by positivity)
          have hr : combDensity G_T Finset.univ / c1_standalone ε * ((40 / 39 : ℝ) * ((T.card : ℝ) - 1)) =
              ((40 / 39 : ℝ) / c1_standalone ε) * (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by ring
          linarith only [hmul, hr]
        have hstep1 := mul_le_mul_of_nonneg_left hprod_rel
          (by positivity : 0 ≤ 48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2)
        have hstep2 := mul_le_mul_of_nonneg_right hclear.1
          (mul_nonneg (by linarith only [hT40r] : 0 ≤ (T.card : ℝ) - 1) hpT_pos.le)
        have heq : (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) * ((40 / 39 : ℝ) / c1_standalone ε) =
            48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / ((L_standalone r ε : ℝ) ^ 2 * c1_standalone ε) := by ring
        have hstep1' : (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) *
            combDensity G'' Finset.univ * (T.card : ℝ) ≤
            (48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / ((L_standalone r ε : ℝ) ^ 2 * c1_standalone ε)) *
              (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by
          have hl : (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) * (combDensity G'' Finset.univ * (T.card : ℝ)) =
              (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) * combDensity G'' Finset.univ * (T.card : ℝ) := by ring
          have hr : (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) * (((40 / 39 : ℝ) / c1_standalone ε) *
              (((T.card : ℝ) - 1) * combDensity G_T Finset.univ)) =
              (48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / ((L_standalone r ε : ℝ) ^ 2 * c1_standalone ε)) *
                (((T.card : ℝ) - 1) * combDensity G_T Finset.univ) := by rw [← heq]; ring
          linarith only [hstep1, hl, hr]
        linarith only [hstep1', hstep2]
      linarith only [ha, hb]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcap_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  rcases core_extract_f3_from_discrete_cap hT_le_n G_T hε0 hε1 hspec_T
      (le_trans hm_sub_ge hT_sub_m_sub) hpT_pos (discrete_cap_inducedFinGraph G'' T hT_cap)
      le_rfl (le_trans hround hT_prod') with ⟨R_T, hRT_reg, hRT_pos, hRT_card⟩
  refine ⟨liftSubset T R_T, isNearlyRegular_liftSubset G'' T R_T (1 + ε) hRT_reg,
    hasPosMinDeg_liftSubset G'' T R_T hRT_pos, ?_⟩
  rw [liftSubset_card]
  have hmul := mul_le_mul_of_nonneg_left hT_sub_m_sub (by positivity : 0 ≤ (1 / 10 : ℝ) * Real.sqrt ε)
  linarith only [hmul, hRT_card]

/-- **Theorem 3(2B.1) (Standalone Gate 2 Dense Positive-Degree Bound — `F3` + `Gate 1` Only).** -/
theorem theorem3_2B_dense_standalone {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hr : 2 ≤ r) {ε p Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p) (hΛ0 : 0 ≤ Λ)
    (hlam : EigenvalueLe (adjMat G) r Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm_sub_ge : m0_F3 ε ≤ c_sub_standalone r ε * p ^ (E2_standalone ε + 1) * (n : ℝ))
    (hΛ : Λ ≤ (39 / 27200 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε *
      (c_sub_standalone r ε * p ^ (E2_standalone ε + 1) * (n : ℝ)))
    (hround : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      (39 / 40 : ℝ) * c1_standalone ε * (c_sub_standalone r ε * p ^ (E2_standalone ε + 1) * (n : ℝ))) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      c_r_standalone r ε * p ^ (E2_standalone ε + 1) * (n : ℝ) < (R.card : ℝ) := by
  have hr1 : 1 ≤ r := by omega
  have hL_ge1 : 1 ≤ L_standalone r ε := L_standalone_pos hr1 hε0 hε1
  have hE2_ge440 : 440 ≤ E2_standalone ε := by
    have h1 : (440 : ℝ) ≤ 440 / ε := by rw [le_div_iff₀ hε0]; linarith
    exact le_trans h1 (le_max_right _ _)
  have hE2_ge2C : 2 * C_sp ε ≤ E2_standalone ε := le_max_left _ _
  have hC_pos : 0 < C_sp ε := lt_trans (by positivity) (C_sp_bounds hε0 hε1).1
  have hc1_pos : 0 < c1_standalone ε := by unfold c1_standalone; positivity
  have hc1_le : c1_standalone ε ≤ 0.001 := by
    unfold c1_standalone
    have hε32 : ε ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hp_le1 : p ≤ 1 := le_trans hdG (combDensity_le_one G Finset.univ (by simpa using hn))
  have hm0_gt : (4462 : ℝ) < m0_F3 ε := m0_F3_gt_4462 hε0 hε1
  set m_lb : ℝ := c_lb_standalone r ε * p ^ (E2_standalone ε + 1) * (n : ℝ)
  set m_sub : ℝ := c_sub_standalone r ε * p ^ (E2_standalone ε + 1) * (n : ℝ)
  have hm_sub_eq : m_sub = (1 / 9 : ℝ) * (c1_standalone ε) ^ (2 * C_sp ε) * m_lb := by
    dsimp [m_sub, m_lb]; unfold c_sub_standalone; ring
  have hm_sub_lt_lb : m_sub < m_lb := by
    have hc_le : (c1_standalone ε) ^ (2 * C_sp ε) ≤ 1 :=
      Real.rpow_le_one hc1_pos.le (by linarith) (by positivity)
    have hlb_pos : 0 < m_lb := by
      have : 0 < m_sub := lt_of_lt_of_le (by linarith) hm_sub_ge
      rw [hm_sub_eq] at this; exact pos_of_mul_pos_right this (by positivity)
    rw [hm_sub_eq]; nlinarith
  have hm20 : (500 : ℝ) ≤ p ^ (20 : ℝ) * (n : ℝ) := by
    have hclb_le1 : c_lb_standalone r ε ≤ 1 := by
      unfold c_lb_standalone; rw [div_le_one (by
        have : (0 : ℝ) < (L_standalone r ε : ℝ) := by exact_mod_cast hL_ge1
        positivity)]
      have hLr : (1 : ℝ) ≤ (L_standalone r ε : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hL_ge1)
      have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ E2_standalone ε := Real.one_le_rpow (by norm_num) (by linarith)
      nlinarith
    have hpE : p ^ (E2_standalone ε + 1) ≤ p ^ (20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp_le1 (by linarith)
    have h1 : m_lb ≤ p ^ (20 : ℝ) * (n : ℝ) := by
      dsimp [m_lb]
      have ha := mul_le_mul_of_nonneg_right hclb_le1 (mul_nonneg (Real.rpow_nonneg hp0.le (E2_standalone ε + 1)) (Nat.cast_nonneg n))
      have hb := mul_le_mul_of_nonneg_right hpE (Nat.cast_nonneg n)
      linarith only [ha, hb]
    linarith only [hm0_gt, hm_sub_ge, hm_sub_lt_lb, h1]
  rcases gate2_steps_1_to_3 G hn hr1 hL_ge1 hp0 hΛ0 (E_2 := E2_standalone ε) (by linarith only [hE2_ge440]) hlam hdG hm20 with
    ⟨m'', G'', _, A', B', lift, hm''_le_n, _, hp''_pos, hm''_ge, hm''p''_ge,
      hac'', hdisj, hunion, hbox_full, hbox_single, _, hlift_ok⟩
  have hm''_ge_lb : m_lb ≤ (m'' : ℝ) := hm''_ge
  have hm''p''_ge_lb : m_lb ≤ combDensity G'' Finset.univ * (m'' : ℝ) := hm''p''_ge
  have hm''_gt_4462 : (4462 : ℝ) < (m'' : ℝ) := by linarith
  have hm''_40 : 40 ≤ m'' := by exact_mod_cast (by linarith : (40 : ℝ) ≤ (m'' : ℝ))
  have hclear := standalone_spectral_clearances hr1 hε0 hε1
  have hR''_ex : ∃ R'' : Finset (Fin m''),
      IsNearlyRegular G'' R'' (1 + ε) ∧
      HasPosMinDeg G'' R'' ∧
      (1 / 10 : ℝ) * Real.sqrt ε * m_sub < (R''.card : ℝ) := by
    set γ : ℝ := (A'.card : ℝ) / (m'' : ℝ)
    by_cases hsub2 : (1 / 3 : ℝ) ≤ γ ∧ γ ≤ 2 / 3 ∧
        combDensity G'' A' < c1_standalone ε * combDensity G'' Finset.univ ∧
        combDensity G'' B' < c1_standalone ε * combDensity G'' Finset.univ
    · -- SUBCASE 2: Balanced sparse pair → Prop 2.4 + Lemma G2.4 + F3 Zero-Increment!
      rcases hsub2 with ⟨hγ_lo, hγ_hi, hdA, hdB⟩
      have hvar_raw := prop2_4_master_degree_variance hm''_40 G'' (by linarith only [hE2_ge440]) hp''_pos hac''
      have hC_lt : C_var_cf (E2_standalone ε) < 1.36 := by
        rcases hE2_ge440.eq_or_lt with hEq | hLt
        · rw [← hEq]; exact C_var_cf_440_lt
        · exact lt_trans (C_var_cf_strictAnti (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr (by linarith only [hE2_ge440])) hLt) C_var_cf_440_lt
      set V : ℝ := 1.36 / (E2_standalone ε) ^ ((3 : ℝ) / 2)
      have hvar : degVar G'' ≤ V :=
        le_trans hvar_raw (div_le_div_of_nonneg_right hC_lt.le (Real.rpow_pos_of_pos (by linarith only [hE2_ge440]) _).le)
      set Λ_box : ℝ := Λ + (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) *
          combDensity G'' Finset.univ * (m'' : ℝ)
      have hspec_raw := lemma_g2_4_cut_vector_cap hm''_40 G'' A' B' hdisj hunion hγ_lo hγ_hi
        hc1_pos hc1_le (by dsimp [V]; positivity) (by dsimp [Λ_box]; positivity) hp''_pos hdA hdB hvar hbox_full
      set dbar'' : ℝ := ((m'' : ℝ) - 1) * combDensity G'' Finset.univ
      have hdbar''_pos : 0 < dbar'' := mul_pos (by linarith only [hm''_gt_4462]) hp''_pos
      have hdbar''_ge : (39 / 40 : ℝ) * m_lb ≤ dbar'' := by
        have hm1 : (39 / 40 : ℝ) * (m'' : ℝ) ≤ (m'' : ℝ) - 1 := by linarith only [hm''_gt_4462]
        have h1 := mul_le_mul_of_nonneg_right hm1 hp''_pos.le
        have heq : (39 / 40 : ℝ) * (m'' : ℝ) * combDensity G'' Finset.univ =
            (39 / 40 : ℝ) * (combDensity G'' Finset.univ * (m'' : ℝ)) := by ring
        dsimp [dbar'']; linarith only [h1, heq, hm''p''_ge_lb]
      have hcap_le : Λ_box + (67.4 * c1_standalone ε + 13.14 * V) * dbar'' ≤
          (1 / 340 : ℝ) * ε ^ ((3 : ℝ) / 2) * dbar'' := by
        have hΛ_dbar : Λ / dbar'' ≤ (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε := by
          rw [div_le_iff₀ hdbar''_pos]
          have h1 : (39 / 40 : ℝ) * m_sub ≤ dbar'' := by linarith only [hm_sub_lt_lb, hdbar''_ge]
          have hmul := mul_le_mul_of_nonneg_left h1
            (by positivity : 0 ≤ (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε)
          have hl : (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε * ((39 / 40 : ℝ) * m_sub) =
              (39 / 27200 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε * m_sub := by ring
          linarith only [hΛ, hmul, hl]
        have hbox_dbar : (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) *
            combDensity G'' Finset.univ * (m'' : ℝ) / dbar'' ≤
            48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2 := by
          rw [div_le_iff₀ hdbar''_pos]
          have hm1 : (m'' : ℝ) ≤ (40 / 39 : ℝ) * ((m'' : ℝ) - 1) := by linarith only [hm''_gt_4462]
          have hmul := mul_le_mul_of_nonneg_left hm1
            (by positivity : 0 ≤ (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) * combDensity G'' Finset.univ)
          have hr : (48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) * combDensity G'' Finset.univ *
              ((40 / 39 : ℝ) * ((m'' : ℝ) - 1)) =
              (48 * 4.25 * (40 / 39 : ℝ) * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) * dbar'' := by
            dsimp [dbar'']; ring
          linarith only [hmul, hr]
        have htot_div : (Λ_box + (67.4 * c1_standalone ε + 13.14 * V) * dbar'') / dbar'' ≤
            (1 / 340 : ℝ) * ε ^ ((3 : ℝ) / 2) := by
          have hsplit : (Λ_box + (67.4 * c1_standalone ε + 13.14 * V) * dbar'') / dbar'' =
              Λ / dbar'' +
              ((48 * 4.25 * (r : ℝ) ^ 2 / (L_standalone r ε : ℝ) ^ 2) * combDensity G'' Finset.univ * (m'' : ℝ)) / dbar'' +
              67.4 * c1_standalone ε + 13.14 * V := by
            dsimp [Λ_box]; field_simp [hdbar''_pos.ne']; ring
          rw [hsplit]; linarith only [hΛ_dbar, hbox_dbar, hclear.2]
        exact (div_le_iff₀ hdbar''_pos).mp htot_div
      have hspec'' : CenteredSpectralCap (adjMat G'') ((1 / 340 : ℝ) * ε ^ ((3 : ℝ) / 2) * dbar'') :=
        ⟨by positivity, fun x hx =>
          le_trans (hspec_raw.2 x hx)
            (mul_le_mul_of_nonneg_right hcap_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))⟩
      have hround'' : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤ dbar'' := by
        have hb : (39 / 40 : ℝ) * c1_standalone ε * m_sub ≤ (39 / 40 : ℝ) * m_lb := by
          have h1 : c1_standalone ε * m_sub ≤ m_lb := by nlinarith only [hc1_le, hm_sub_lt_lb, hm0_gt, hm_sub_ge]
          linarith only [h1]
        linarith only [hround, hb, hdbar''_ge]
      rcases core_extract_f3_from_all_scale_cap hm''_le_n G'' hε0 hε1
          (by linarith only [hE2_ge2C, hC_pos]) hspec''
          (by linarith only [hm_sub_ge, hm_sub_lt_lb, hm''_ge_lb]) hp''_pos hac'' le_rfl hround'' with
        ⟨R'', hR''_reg, hR''_pos, hR''_card⟩
      refine ⟨R'', hR''_reg, hR''_pos, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left (by linarith only [hm_sub_lt_lb, hm''_ge_lb] : m_sub ≤ (m'' : ℝ))
        (by positivity : 0 ≤ (1 / 10 : ℝ) * Real.sqrt ε)
      linarith only [hmul, hR''_card]
    · -- SUBCASE 1: Single-box Q ⊆ A' or Q ⊆ B' → Lemma G2.3 at F3's (γ_0, ε_0, C_sp) → F3 Core!
      exact standalone_subcase1_extract hm''_le_n G'' A' B' hdisj hunion hr1 hε0 hε1 hp''_pos hac''
        hm_sub_eq hm_sub_ge hm''_ge_lb hm''p''_ge_lb hΛ hround hbox_single hsub2
  rcases hR''_ex with ⟨R'', hR''_reg, hR''_pos, hR''_card⟩
  rcases hlift_ok ε R'' hR''_reg hR''_pos with ⟨hR_reg, hR_pos, hR_card_eq⟩
  refine ⟨lift R'', hR_reg, hR_pos, ?_⟩
  rw [hR_card_eq]; unfold c_r_standalone; dsimp [m_sub] at hR''_card; linarith

/-- Helper: pure real numeric inequalities for `theorem3_2B_sparse_standalone`. -/
lemma standalone_sparse_numeric {n r : ℕ} (hr : 2 ≤ r) {ε β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hn1 : n1_standalone r ε β ≤ (n : ℝ)) :
    let a : ℝ := 3 * β / (4 * (E2_standalone ε + 1))
    let a' : ℝ := 2 * β / (3 * (E2_standalone ε + 1))
    let p_0 : ℝ := (n : ℝ) ^ (-a)
    2 ≤ n ∧
    (0 : ℝ) < p_0 ∧
    (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ∧
    m0_F3 ε ≤ c_sub_standalone r ε * p_0 ^ (E2_standalone ε + 1) * (n : ℝ) ∧
    (n : ℝ) ^ (1 - β) ≤ (39 / 27200 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε *
      (c_sub_standalone r ε * p_0 ^ (E2_standalone ε + 1) * (n : ℝ)) ∧
    3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      (39 / 40 : ℝ) * c1_standalone ε * (c_sub_standalone r ε * p_0 ^ (E2_standalone ε + 1) * (n : ℝ)) ∧
    (n : ℝ) ^ a' ≤ c_r_standalone r ε * p_0 ^ (E2_standalone ε + 1) * (n : ℝ) := by
  intro a a' p_0
  have hr1 : 1 ≤ r := by omega
  have hL_ge1 : 1 ≤ L_standalone r ε := L_standalone_pos hr1 hε0 hε1
  have hE2_ge : 440 ≤ E2_standalone ε := by
    have : (440 : ℝ) ≤ 440 / ε := by rw [le_div_iff₀ hε0]; linarith
    exact le_trans this (le_max_right _ _)
  have hC_pos : 0 < C_sp ε := lt_trans (by positivity) (C_sp_bounds hε0 hε1).1
  have hc1_pos : 0 < c1_standalone ε := by unfold c1_standalone; positivity
  have hc1_le : c1_standalone ε ≤ 1 / 280000 := by
    unfold c1_standalone
    have : ε ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  have hclb_pos : 0 < c_lb_standalone r ε := by
    unfold c_lb_standalone
    have : (0 : ℝ) < (L_standalone r ε : ℝ) := by exact_mod_cast hL_ge1
    positivity
  have hclb_le1 : c_lb_standalone r ε ≤ 1 := by
    unfold c_lb_standalone; rw [div_le_one (by
      have : (0 : ℝ) < (L_standalone r ε : ℝ) := by exact_mod_cast hL_ge1
      positivity)]
    have hLr : (1 : ℝ) ≤ (L_standalone r ε : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hL_ge1)
    have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ E2_standalone ε := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  have hcsub_pos : 0 < c_sub_standalone r ε := by unfold c_sub_standalone; positivity
  have hcsub_le1 : c_sub_standalone r ε ≤ 1 := by
    unfold c_sub_standalone
    have h1 : (c1_standalone ε) ^ (2 * C_sp ε) ≤ 1 := Real.rpow_le_one hc1_pos.le (by linarith) (by positivity)
    nlinarith
  have hε52_le1 : ε ^ ((5 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  have hε52_eq : ε ^ ((5 : ℝ) / 2) = ε ^ 2 * Real.sqrt ε := by
    rw [show ((5 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_two, Real.sqrt_eq_rpow]
  have hε32_eq : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_one, Real.sqrt_eq_rpow]
  set M : ℝ := M_standalone_sparse r ε β
  have hM_ge : (16000 : ℝ) ≤ M := by
    dsimp [M, M_standalone_sparse]; rw [le_div_iff₀ (by positivity)]
    have hden : β * ε ^ ((5 : ℝ) / 2) * c1_standalone ε * (c_sub_standalone r ε) ^ 2 ≤ 1 := by
      have h1 : β * ε ^ ((5 : ℝ) / 2) ≤ 1 := mul_le_one₀ hβ1 (by positivity) hε52_le1
      have h2 : c1_standalone ε * (c_sub_standalone r ε) ^ 2 ≤ 1 :=
        mul_le_one₀ (by linarith only [hc1_le]) (sq_nonneg _) (pow_le_one₀ hcsub_pos.le hcsub_le1)
      rw [mul_assoc (β * ε ^ ((5 : ℝ) / 2))]
      exact mul_le_one₀ h1 (by positivity) h2
    nlinarith
  have hlog6M_gt : (10 : ℝ) < Real.log (6 * M) := by
    have h1 : (96000 : ℝ) ≤ 6 * M := by linarith
    have h2 := Real.log_le_log (by norm_num) h1
    have h3 : (10 : ℝ) < Real.log 96000 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have he10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he10]
      have ha : Real.exp 1 ^ 10 < (30 / 11 : ℝ) ^ 10 :=
        pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
      have hb : (30 / 11 : ℝ) ^ 10 < 96000 := by norm_num
      linarith
    linarith
  set x0 : ℝ := 2 * M * Real.log (6 * M)
  have hx0_pos : 0 < x0 := by dsimp [x0]; positivity
  set x : ℝ := (n : ℝ) ^ (β / 4)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0_pos _) hn1
  have hx_ge : x0 ≤ x := by
    dsimp [x]
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0_pos _).le hn1 (by positivity : 0 ≤ β / 4)
    rw [← Real.rpow_mul hx0_pos.le, show 4 / β * (β / 4) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have h20M : 20 * M ≤ x := by dsimp [x0] at hx_ge; nlinarith
  have hx_gt_320k : (320000 : ℝ) ≤ x := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    by_contra hlt; push Not at hlt
    linarith [Real.rpow_le_one hn_pos.le hlt.le (by positivity : 0 ≤ β / 4)]
  have hx_le_n : x ≤ (n : ℝ) := by
    calc x = (n : ℝ) ^ (β / 4) := rfl
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      _ = (n : ℝ) := Real.rpow_one _
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith only [hx_gt_320k, hx_le_n] : (2 : ℝ) ≤ (n : ℝ))
  have hlog_n : Real.log (n : ℝ) = (4 / β) * Real.log x := by
    dsimp [x]; rw [Real.log_rpow hn_pos]; field_simp
  have hp0_pos : 0 < p_0 := Real.rpow_pos_of_pos hn_pos _
  have hpot_eq : p_0 ^ (E2_standalone ε + 1) * (n : ℝ) = (n : ℝ) ^ (1 - 3 / 4 * β) := by
    dsimp [p_0]; rw [← Real.rpow_mul hn_pos.le]
    have hexp : -a * (E2_standalone ε + 1) = -(3 / 4 * β) := by
      dsimp [a]; field_simp [(by linarith : E2_standalone ε + 1 ≠ 0)]
    rw [hexp]
    conv_lhs => rw [show (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) =
      (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hpot_ge_x : x ≤ p_0 ^ (E2_standalone ε + 1) * (n : ℝ) := by
    rw [hpot_eq]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1])
  -- (1) Turan branch beats n^a'
  have hna'_le : (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) := by
    have h3E_lt_x : 3 * (E2_standalone ε + 1) < x := by
      have hE_ub : 3 * (E2_standalone ε + 1) < 8000 / ε ^ ((3 : ℝ) / 2) := by
        have hC := C_sp_bounds hε0 hε1
        have hlog17 : Real.log (17 / Real.sqrt ε) ≤ 17 / Real.sqrt ε := by
          linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 17 / Real.sqrt ε)]
        have hE2_le : E2_standalone ε ≤ 1500 / ε ^ ((3 : ℝ) / 2) := by
          unfold E2_standalone
          refine max_le ?_ ?_
          · have h1 : 2 * C_sp ε ≤ 2 * (44 * (17 / Real.sqrt ε) / ε) := by
              have := div_le_div_of_nonneg_right (by linarith only [hlog17] : 44 * Real.log (17 / Real.sqrt ε) ≤ 44 * (17 / Real.sqrt ε)) hε0.le
              linarith only [hC.2, this]
            have h2 : 2 * (44 * (17 / Real.sqrt ε) / ε) = 1496 / ε ^ ((3 : ℝ) / 2) := by
              rw [hε32_eq]; field_simp [hε0.ne', (Real.sqrt_pos.mpr hε0).ne']; ring
            have hpos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
            have h3 : 1496 / ε ^ ((3 : ℝ) / 2) ≤ 1500 / ε ^ ((3 : ℝ) / 2) :=
              div_le_div_of_nonneg_right (by norm_num) hpos.le
            linarith only [h1, h2, h3]
          · rw [div_le_div_iff₀ hε0 (Real.rpow_pos_of_pos hε0 _), hε32_eq]
            have hsqε : Real.sqrt ε ≤ 1 := by
              calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
                _ = 1 := Real.sqrt_one
            nlinarith only [hε0, hsqε]
        have h1_le : (1 : ℝ) ≤ 1 / ε ^ ((3 : ℝ) / 2) := by
          rw [one_le_div (Real.rpow_pos_of_pos hε0 _)]
          exact Real.rpow_le_one hε0.le hε1 (by norm_num)
        have hlt_num : 4503 / ε ^ ((3 : ℝ) / 2) < 8000 / ε ^ ((3 : ℝ) / 2) :=
          div_lt_div_of_pos_right (by norm_num) (Real.rpow_pos_of_pos hε0 _)
        have hsum : 3 * (1500 / ε ^ ((3 : ℝ) / 2) + 1 / ε ^ ((3 : ℝ) / 2)) = 4503 / ε ^ ((3 : ℝ) / 2) := by ring
        linarith only [hE2_le, h1_le, hsum, hlt_num]
      have hM_gt : 8000 / ε ^ ((3 : ℝ) / 2) ≤ M := by
        dsimp [M, M_standalone_sparse]
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hε0 _) (by positivity)]
        have hfac : β * ε * c1_standalone ε * (c_sub_standalone r ε) ^ 2 ≤ 1 := by
          have h1 : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1
          have h2 : c1_standalone ε * (c_sub_standalone r ε) ^ 2 ≤ 1 :=
            mul_le_one₀ (by linarith only [hc1_le]) (sq_nonneg _) (pow_le_one₀ hcsub_pos.le hcsub_le1)
          rw [mul_assoc (β * ε)]
          exact mul_le_one₀ h1 (by positivity) h2
        have h52 : ε ^ ((5 : ℝ) / 2) = ε * ε ^ ((3 : ℝ) / 2) := by rw [hε52_eq, hε32_eq]; ring
        rw [h52]
        have hmul := mul_le_mul_of_nonneg_right
          (show 8000 * (β * ε * c1_standalone ε * (c_sub_standalone r ε) ^ 2) ≤ 16000 by linarith only [hfac])
          (Real.rpow_pos_of_pos hε0 ((3 : ℝ) / 2)).le
        have hl : 8000 * (β * (ε * ε ^ ((3 : ℝ) / 2)) * c1_standalone ε * (c_sub_standalone r ε) ^ 2) =
            8000 * (β * ε * c1_standalone ε * (c_sub_standalone r ε) ^ 2) * ε ^ ((3 : ℝ) / 2) := by ring
        linarith only [hmul, hl]
      linarith only [hE_ub, hM_gt, h20M, hM_ge]
    exact gate2_sparse_turan_step hβ0 hβ1 (by linarith only [hE2_ge]) hn_pos hn_ge1
      (by linarith only [hx_gt_320k]) h3E_lt_x
  -- (2) m_sub ≥ m0_F3 ε
  have hm0_ok : m0_F3 ε ≤ c_sub_standalone r ε * p_0 ^ (E2_standalone ε + 1) * (n : ℝ) := by
    have hlog : Real.log (175 / ε) ≤ 175 / ε := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 175 / ε)]
    have hm0_ub : m0_F3 ε ≤ 151200 / ε ^ 2 := by
      unfold m0_F3
      have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 864 / ε)
      have h2 : 864 / ε * (175 / ε) = 151200 / ε ^ 2 := by ring
      linarith only [h1, h2]
    have hdiv_le : 151200 / ε ^ 2 ≤ c_sub_standalone r ε * (20 * M) := by
      dsimp [M, M_standalone_sparse]
      rw [show c_sub_standalone r ε * (20 * (16000 / (β * ε ^ ((5 : ℝ) / 2) * c1_standalone ε * (c_sub_standalone r ε) ^ 2))) =
          320000 * c_sub_standalone r ε / (β * ε ^ ((5 : ℝ) / 2) * c1_standalone ε * (c_sub_standalone r ε) ^ 2) by ring,
          div_le_div_iff₀ (sq_pos_of_pos hε0) (by positivity)]
      have hsqε : Real.sqrt ε ≤ 1 := by
        calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
          _ = 1 := Real.sqrt_one
      have hfac : β * Real.sqrt ε * c1_standalone ε * c_sub_standalone r ε ≤ 1 := by
        have h1 : β * Real.sqrt ε ≤ 1 := mul_le_one₀ hβ1 (Real.sqrt_nonneg _) hsqε
        have h2 : c1_standalone ε * c_sub_standalone r ε ≤ 1 := mul_le_one₀ (by linarith only [hc1_le]) hcsub_pos.le hcsub_le1
        rw [mul_assoc (β * Real.sqrt ε)]
        exact mul_le_one₀ h1 (by positivity) h2
      rw [hε52_eq]
      have hmul := mul_le_mul_of_nonneg_right
        (show 151200 * (β * Real.sqrt ε * c1_standalone ε * c_sub_standalone r ε) ≤ 320000 by nlinarith)
        (mul_pos (sq_pos_of_pos hε0) hcsub_pos).le
      have hl : 151200 * (β * (ε ^ 2 * Real.sqrt ε) * c1_standalone ε * (c_sub_standalone r ε) ^ 2) =
          151200 * (β * Real.sqrt ε * c1_standalone ε * c_sub_standalone r ε) * (ε ^ 2 * c_sub_standalone r ε) := by ring
      have hr : 320000 * c_sub_standalone r ε * ε ^ 2 = 320000 * (ε ^ 2 * c_sub_standalone r ε) := by ring
      linarith only [hmul, hl, hr]
    have hmul_x := mul_le_mul_of_nonneg_left (le_trans h20M hpot_ge_x) hcsub_pos.le
    linarith only [hm0_ub, hdiv_le, hmul_x]
  -- (3) Spectral hypothesis
  have hΛ_ok : (n : ℝ) ^ (1 - β) ≤ (39 / 27200 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε *
      (c_sub_standalone r ε * p_0 ^ (E2_standalone ε + 1) * (n : ℝ)) := by
    have h1 : (n : ℝ) ^ (1 - β) * x = p_0 ^ (E2_standalone ε + 1) * (n : ℝ) := by
      rw [hpot_eq]; dsimp [x]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hge1 : 1 ≤ (39 / 27200 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε * c_sub_standalone r ε * x := by
      have hM_lb : (27200 / 39 : ℝ) / (ε ^ ((3 : ℝ) / 2) * c1_standalone ε * c_sub_standalone r ε) ≤ M := by
        dsimp [M, M_standalone_sparse]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : β * ε * c_sub_standalone r ε ≤ 1 :=
          mul_le_one₀ (mul_le_one₀ hβ1 hε0.le hε1) hcsub_pos.le hcsub_le1
        have h52 : ε ^ ((5 : ℝ) / 2) = ε * ε ^ ((3 : ℝ) / 2) := by rw [hε52_eq, hε32_eq]; ring
        rw [h52]
        have hpos_fac : 0 < ε ^ ((3 : ℝ) / 2) * c1_standalone ε * c_sub_standalone r ε := by positivity
        have hmul := mul_le_mul_of_nonneg_right
          (show (27200 / 39 : ℝ) * (β * ε * c_sub_standalone r ε) ≤ 16000 by nlinarith) hpos_fac.le
        have hl : (27200 / 39 : ℝ) * (β * (ε * ε ^ ((3 : ℝ) / 2)) * c1_standalone ε * (c_sub_standalone r ε) ^ 2) =
            (27200 / 39 : ℝ) * (β * ε * c_sub_standalone r ε) * (ε ^ ((3 : ℝ) / 2) * c1_standalone ε * c_sub_standalone r ε) := by ring
        linarith only [hmul, hl]
      have h2 := (div_le_iff₀ (by positivity)).mp (le_trans hM_lb (by linarith : M ≤ x))
      have hlhs : (39 / 27200 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε * c_sub_standalone r ε * x =
          (x * (ε ^ ((3 : ℝ) / 2) * c1_standalone ε * c_sub_standalone r ε)) / (27200 / 39 : ℝ) := by ring
      rw [hlhs, one_le_div (by norm_num)]; exact h2
    have hmul := mul_le_mul_of_nonneg_left hge1 (Real.rpow_pos_of_pos hn_pos (1 - β)).le
    have hrhs : (n : ℝ) ^ (1 - β) * ((39 / 27200 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε *
        c_sub_standalone r ε * x) =
        (39 / 27200 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε *
          (c_sub_standalone r ε * ((n : ℝ) ^ (1 - β) * x)) := by ring
    rw [hrhs, h1] at hmul; linarith
  -- (4) Rounding hypothesis
  have hround_ok : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      (39 / 40 : ℝ) * c1_standalone ε * (c_sub_standalone r ε * p_0 ^ (E2_standalone ε + 1) * (n : ℝ)) := by
    have hinv := claim_x_div_log_3x (by linarith only [hM_ge] : 1 ≤ M) hx_ge
    have hM_log : M * Real.log (3 * x) < x :=
      (lt_div_iff₀ (Real.log_pos (by linarith only [hx_gt_320k]))).mp hinv
    have hlog_2n : Real.log (2 * (n : ℝ) + 1) < (4 / β) * Real.log (3 * x) := by
      have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlt1 : Real.log (2 * (n : ℝ) + 1) < Real.log (3 * (n : ℝ)) :=
        Real.log_lt_log (by linarith only [hn2_r]) (by linarith only [hn2_r])
      have hmul3 : Real.log (3 * (n : ℝ)) = Real.log 3 + Real.log (n : ℝ) :=
        Real.log_mul (by norm_num) hn_pos.ne'
      have hmul3x : Real.log (3 * x) = Real.log 3 + Real.log x :=
        Real.log_mul (by norm_num) (by linarith only [hx_gt_320k])
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h4b : (1 : ℝ) < 4 / β := by rw [one_lt_div hβ0]; linarith only [hβ1]
      have h3_lt : Real.log 3 + (4 / β) * Real.log x < (4 / β) * (Real.log 3 + Real.log x) := by
        have := mul_lt_mul_of_pos_right h4b hlog3_pos; linarith only [this]
      rw [hmul3, hlog_n] at hlt1; rw [hmul3x]; linarith only [hlt1, h3_lt]
    have hcoef_le : (3260 / ε ^ ((5 : ℝ) / 2)) * (4 / β) ≤
        (39 / 40 : ℝ) * c1_standalone ε * c_sub_standalone r ε * M := by
      dsimp [M, M_standalone_sparse]
      have hrhs : (39 / 40 : ℝ) * c1_standalone ε * c_sub_standalone r ε *
          (16000 / (β * ε ^ ((5 : ℝ) / 2) * c1_standalone ε * (c_sub_standalone r ε) ^ 2)) =
          (15600 / c_sub_standalone r ε) / (β * ε ^ ((5 : ℝ) / 2)) := by
        field_simp [hβ0.ne', (Real.rpow_pos_of_pos hε0 ((5 : ℝ) / 2)).ne', hc1_pos.ne', hcsub_pos.ne']; ring
      have hlhs : (3260 / ε ^ ((5 : ℝ) / 2)) * (4 / β) = 13040 / (β * ε ^ ((5 : ℝ) / 2)) := by ring
      rw [hrhs, hlhs]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [le_div_iff₀ hcsub_pos]; linarith only [hcsub_le1]
    have h1 := mul_lt_mul_of_pos_left hlog_2n (by positivity : 0 < 3260 / ε ^ ((5 : ℝ) / 2))
    have h2 := mul_le_mul_of_nonneg_right hcoef_le (Real.log_pos (show (1 : ℝ) < 3 * x by linarith only [hx_gt_320k])).le
    have h3 := mul_lt_mul_of_pos_left hM_log (by positivity : 0 < (39 / 40 : ℝ) * c1_standalone ε * c_sub_standalone r ε)
    have h4 := mul_le_mul_of_nonneg_left hpot_ge_x (by positivity : 0 ≤ (39 / 40 : ℝ) * c1_standalone ε * c_sub_standalone r ε)
    have heq1 : 3260 / ε ^ ((5 : ℝ) / 2) * (4 / β * Real.log (3 * x)) =
        3260 / ε ^ ((5 : ℝ) / 2) * (4 / β) * Real.log (3 * x) := by ring
    have heq2 : (39 / 40 : ℝ) * c1_standalone ε * c_sub_standalone r ε * M * Real.log (3 * x) =
        (39 / 40 : ℝ) * c1_standalone ε * c_sub_standalone r ε * (M * Real.log (3 * x)) := by ring
    have heq3 : (39 / 40 : ℝ) * c1_standalone ε * c_sub_standalone r ε * (p_0 ^ (E2_standalone ε + 1) * (n : ℝ)) =
        (39 / 40 : ℝ) * c1_standalone ε * (c_sub_standalone r ε * p_0 ^ (E2_standalone ε + 1) * (n : ℝ)) := by ring
    linarith only [h1, h2, h3, h4, heq1, heq2, heq3]
  -- (5) Dense branch beats n^a'
  have hbeat : (n : ℝ) ^ a' ≤ c_r_standalone r ε * p_0 ^ (E2_standalone ε + 1) * (n : ℝ) := by
    unfold c_r_standalone
    rw [mul_assoc (Real.sqrt ε / 10 * c_sub_standalone r ε), hpot_eq]
    have ha'_le : a' ≤ 1 / 660 := by
      dsimp [a']; rw [div_le_div_iff₀ (by linarith only [hE2_ge]) (by norm_num)]; linarith only [hβ1, hE2_ge]
    have hexp_ge : (1 / 8 : ℝ) ≤ 1 - 3 / 4 * β - a' := by linarith only [hβ1, ha'_le]
    have hsq_x : Real.sqrt x ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := by
      have hx_le_n14 : x ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1])
      calc Real.sqrt x ≤ Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt hx_le_n14
        _ = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        _ = (n : ℝ) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge
    have hsq_ge : 10 / (Real.sqrt ε * c_sub_standalone r ε) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) (by linarith only [hx_gt_320k]), div_pow, mul_pow, Real.sq_sqrt hε0.le]
      have hM_ge_sq : 100 / (ε * (c_sub_standalone r ε) ^ 2) ≤ M := by
        dsimp [M, M_standalone_sparse]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : β * ε ^ ((3 : ℝ) / 2) * c1_standalone ε ≤ 1 := by
          have h1 : β * ε ^ ((3 : ℝ) / 2) ≤ 1 :=
            mul_le_one₀ hβ1 (Real.rpow_pos_of_pos hε0 _).le (Real.rpow_le_one hε0.le hε1 (by norm_num))
          exact mul_le_one₀ h1 hc1_pos.le (by linarith only [hc1_le])
        have h52 : ε ^ ((5 : ℝ) / 2) = ε * ε ^ ((3 : ℝ) / 2) := by rw [hε52_eq, hε32_eq]; ring
        rw [h52]
        have hpos_fac : 0 < ε * (c_sub_standalone r ε) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right
          (show 100 * (β * ε ^ ((3 : ℝ) / 2) * c1_standalone ε) ≤ 16000 by linarith only [hfac]) hpos_fac.le
        have hl : 100 * (β * (ε * ε ^ ((3 : ℝ) / 2)) * c1_standalone ε * (c_sub_standalone r ε) ^ 2) =
            100 * (β * ε ^ ((3 : ℝ) / 2) * c1_standalone ε) * (ε * (c_sub_standalone r ε) ^ 2) := by ring
        linarith only [hmul, hl]
      linarith only [hM_ge_sq, h20M, hM_ge]
    have hmul := mul_le_mul_of_nonneg_right (le_trans hsq_ge hsq_x) (Real.rpow_pos_of_pos hn_pos a').le
    rw [← Real.rpow_add hn_pos, show 1 - 3 / 4 * β - a' + a' = 1 - 3 / 4 * β by ring] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul
      (by positivity : 0 ≤ Real.sqrt ε / 10 * c_sub_standalone r ε)
    have hcancel : Real.sqrt ε / 10 * c_sub_standalone r ε *
        (10 / (Real.sqrt ε * c_sub_standalone r ε) * (n : ℝ) ^ a') = (n : ℝ) ^ a' := by
      field_simp [(Real.sqrt_pos.mpr hε0).ne', hcsub_pos.ne']
    linarith only [hmul2, hcancel]
  exact ⟨hn2, hp0_pos, hna'_le, hm0_ok, hΛ_ok, hround_ok, hbeat⟩

/-- **Theorem 3(2B.2) (Standalone Gate 2 `r`-Independent Sparse Bound):**
Under `EigenvalueLe (adjMat G) r (n^{1-β})` (`r ≥ 2`), for all `n ≥ n1_standalone r ε β`:
`f(G, 1 + ε) ≥ n^{2 β / (3 (E_2(ε) + 1))} ≥ n^{β ε / (235 ln(17 / √ε))}`! -/
theorem theorem3_2B_sparse_standalone {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 2 ≤ r) {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlam : EigenvalueLe (adjMat G) r ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_standalone r ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (2 * β / (3 * (E2_standalone ε + 1))) ≤ (R.card : ℝ) ∧
      (n : ℝ) ^ (β * ε / (235 * Real.log (17 / Real.sqrt ε))) ≤ (R.card : ℝ) := by
  rcases standalone_sparse_numeric hr hε0 hε1 hβ0 hβ1 hn1 with
    ⟨hn2, hp0_pos, hna'_le, hm0_ok, hΛ_ok, hround_ok, hbeat⟩
  set a : ℝ := 3 * β / (4 * (E2_standalone ε + 1))
  set p_0 : ℝ := (n : ℝ) ^ (-a)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp_cmp : β * ε / (235 * Real.log (17 / Real.sqrt ε)) ≤ 2 * β / (3 * (E2_standalone ε + 1)) := by
    have hE2_lt := E2_standalone_lt hε0 hε1
    have hlog17 : (2.83 : ℝ) < Real.log (17 / Real.sqrt ε) := by
      have hsqε : Real.sqrt ε ≤ 1 := by
        calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
          _ = 1 := Real.sqrt_one
      have h1 : (17 : ℝ) ≤ 17 / Real.sqrt ε := by rw [le_div_iff₀ (Real.sqrt_pos.mpr hε0)]; linarith
      have h2 := Real.log_le_log (by norm_num) h1
      linarith [log_17_gt_283]
    have hE2_pos : 0 < E2_standalone ε := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : E2_standalone ε + 1 < 156.5 * Real.log (17 / Real.sqrt ε) / ε := by
      have h1e : (1 : ℝ) < 0.5 * Real.log (17 / Real.sqrt ε) / ε := by
        rw [lt_div_iff₀ hε0]; linarith only [hlog17, hε1]
      have hsum : 156 * Real.log (17 / Real.sqrt ε) / ε + 0.5 * Real.log (17 / Real.sqrt ε) / ε =
          156.5 * Real.log (17 / Real.sqrt ε) / ε := by ring
      linarith only [hE2_lt, h1e, hsum]
    have hmul := mul_lt_mul_of_pos_right h1 hε0
    rw [div_mul_cancel₀ _ hε0.ne'] at hmul
    have h2 : 3 * (E2_standalone ε + 1) * ε < 470 * Real.log (17 / Real.sqrt ε) := by linarith
    have h3 := mul_lt_mul_of_pos_left h2 hβ0
    linarith
  have hpow_cmp : (n : ℝ) ^ (β * ε / (235 * Real.log (17 / Real.sqrt ε))) ≤
      (n : ℝ) ^ (2 * β / (3 * (E2_standalone ε + 1))) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_cmp
  by_cases hsparse : combDensity G Finset.univ < p_0
  · rcases turan_indep_set G hn2 with ⟨I, hI_ind, hI_turan⟩
    have hd0 := combDensity_nonneg G Finset.univ (by simpa using hn2)
    have hden_pos : 0 < ((n : ℝ) - 1) * combDensity G Finset.univ + 1 := by
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith only [hn2r, hd0]
    have hden_lt : ((n : ℝ) - 1) * combDensity G Finset.univ + 1 < (n : ℝ) ^ (1 - a) + 1 := by
      have h1 : ((n : ℝ) - 1) * combDensity G Finset.univ < (n : ℝ) * p_0 := by
        nlinarith [mul_lt_mul_of_pos_left hsparse hn_pos]
      have h2 : (n : ℝ) * p_0 = (n : ℝ) ^ (1 - a) := by
        dsimp [p_0]; rw [show 1 - a = 1 + (-a) by ring, Real.rpow_add hn_pos, Real.rpow_one]
      linarith
    have hturan_gt : (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ≤ (I.card : ℝ) :=
      le_trans (div_le_div_of_nonneg_left hn_pos.le hden_pos hden_lt.le) hI_turan
    have hcard := le_trans hna'_le hturan_gt
    exact ⟨I, isNearlyRegular_of_isIndepSet G I (1 + ε) hI_ind, hcard, le_trans hpow_cmp hcard⟩
  · push Not at hsparse
    rcases theorem3_2B_dense_standalone G hn2 hr hε0 hε1 hp0_pos (Real.rpow_pos_of_pos hn_pos _).le
        hlam hsparse hm0_ok hΛ_ok hround_ok with ⟨R, hR_reg, _, hR_card⟩
    have hcard : (n : ℝ) ^ (2 * β / (3 * (E2_standalone ε + 1))) ≤ (R.card : ℝ) := by
      linarith only [hR_card, hbeat]
    exact ⟨R, hR_reg, hcard, le_trans hpow_cmp hcard⟩

/-- Centered Corollaries of Theorem 3(2B) (`r ↦ r + 1`, identical `p`- and `n`-exponents!). -/
theorem theorem3_2B_dense_standalone_centered {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hr : 1 ≤ r) {ε p Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p) (hΛ0 : 0 ≤ Λ)
    (hlam : CenteredEigenvalueLe (adjMat G) r Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm_sub_ge : m0_F3 ε ≤ c_sub_standalone (r + 1) ε * p ^ (E2_standalone ε + 1) * (n : ℝ))
    (hΛ : Λ ≤ (39 / 27200 : ℝ) * ε ^ ((3 : ℝ) / 2) * c1_standalone ε *
      (c_sub_standalone (r + 1) ε * p ^ (E2_standalone ε + 1) * (n : ℝ)))
    (hround : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      (39 / 40 : ℝ) * c1_standalone ε * (c_sub_standalone (r + 1) ε * p ^ (E2_standalone ε + 1) * (n : ℝ))) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      c_r_standalone (r + 1) ε * p ^ (E2_standalone ε + 1) * (n : ℝ) < (R.card : ℝ) :=
  theorem3_2B_dense_standalone G hn (by omega) hε0 hε1 hp0 hΛ0
    (centeredEigenvalueLe_to_eigenvalueLe (adjMat G) r Λ hlam) hdG hm_sub_ge hΛ hround

theorem theorem3_2B_sparse_standalone_centered {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 1 ≤ r) {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlam : CenteredEigenvalueLe (adjMat G) r ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_standalone (r + 1) ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (2 * β / (3 * (E2_standalone ε + 1))) ≤ (R.card : ℝ) ∧
      (n : ℝ) ^ (β * ε / (235 * Real.log (17 / Real.sqrt ε))) ≤ (R.card : ℝ) :=
  theorem3_2B_sparse_standalone G (by omega) hε0 hε1 hβ0 hβ1
    (centeredEigenvalueLe_to_eigenvalueLe (adjMat G) r _ hlam) hn1

end Theorem3_2_Gate2

end M1SpecAKS
