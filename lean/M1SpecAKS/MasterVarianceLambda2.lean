import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import M1SpecAKS.Theorem1

/-!
# Theorem 2 — Gate 1 Finite-`m` Master Degree Variance & Classical `λ_2(A) ≤ Λ`

Unconditionally formalizes on finite `SimpleGraph (Fin n)` with ZERO `O(·)` asymptotic terms
and ZERO projector `P_n` in the hypothesis:
1. **Classical Eigenvalue Bounds (`EigenvalueLe`, `SecondEigenvalueLe`, `CenteredEigenvalueLe`):**
   Courant–Fischer characterization of `λ_{r+1}(A) ≤ Λ` and `λ_2(A) ≤ Λ`, 5-line hereditary
   Cauchy interlacing onto induced subgraphs, and full bridge to Mathlib's real symmetric
   Spectral Theorem (`Matrix.IsHermitian.eigenvectorBasis`).
2. **Lemma 2.1:** Exact lower degree floor `δ_low ≡ 0` (`degZ G' v > -1/(2E)`), `L_1 ≤ 1/(2E)`,
   and finite-interval layer-cake variance bound.
3. **Lemma 2.2:** Exact discrete retained-`e_1` master inequality `(DMI)` via `powersetCard`
   averaging and over-cancellation `(OC)` (`Δ_disc ≤ 0` for `m ≥ 40`, `β < 1/28`, `s ≤ 0.30`).
4. **Lemma 2.3:** Zero-residual two-zone ceiling rounding (`Φ_1` on `[b_0, 1]`, `Φ_2` on `(1, ∞)`)
   valid for all `k ≥ 1`, `m ≥ 40`, `E ≥ 50`.
5. **Proposition 2.4 (`Theorem 2(1)`):** Closed-form quadrature `C_var_cf(E)` (`Var(d/d̄) ≤
   C_var_cf(E) / E^{3/2}` for all `m ≥ 40, E ≥ 50`), strict monotonicity on `[50, ∞)`,
   checkpoint bounds (`50 < 2.58`, `120.8 < 1.66`, `240 < 1.46`, `440 < 1.36`, `500 < 1.34`),
   and asymptotic ceiling `< 1.125`.
6. **Lemma 2.5:** 5-line eigenbasis Perron-alignment reduction from `SecondEigenvalueLe` + `degVar`.
7. **Theorem 2(2):** Classical `λ_2(A) ≤ Λ` dense `f^+` and sparse `f` bounds for BOTH:
   - Part 1: Upgraded `E_{λ_2}(ε) = 240 (ln(e/ε))^{1/3} / ε` (paired with `G3-5`),
   - Part 2: Exact `F3` baseline `E(ε) = C_sp(ε)` identically on `(0, 1]`.
-/

open Finset BigOperators

namespace M1SpecAKS

/-! ## Section 1: Classical `λ_{r+1}(A) ≤ Λ`, Cauchy Interlacing & Mathlib Spectral Bridge -/

section ClassicalEigenvalues

/-- Classical `(r + 1)`-th eigenvalue upper bound `λ_{r+1}(A) ≤ Λ` (Courant–Fischer Min–Max):
there exist `r` vectors `u_0, …, u_{r-1}` on whose orthogonal complement `xᵀ A x ≤ Λ ‖x‖²`. -/
def EigenvalueLe {n : ℕ} (A : Fin n → Fin n → ℝ) (r : ℕ) (Λ : ℝ) : Prop :=
  ∃ u : Fin r → Fin n → ℝ,
    ∀ x : Fin n → ℝ, (∀ j : Fin r, ∑ i : Fin n, u j i * x i = 0) →
      quadForm A x ≤ Λ * ∑ i : Fin n, (x i) ^ 2

/-- Classical second adjacency eigenvalue upper bound `λ_2(A) ≤ Λ` (zero projector `P_n`). -/
def SecondEigenvalueLe {n : ℕ} (A : Fin n → Fin n → ℝ) (Λ : ℝ) : Prop :=
  EigenvalueLe A 1 Λ

/-- Centered `(r + 1)`-th eigenvalue upper bound `λ_{r+1}^⊥(A) ≤ Λ` on `1_n^⊥`. -/
def CenteredEigenvalueLe {n : ℕ} (A : Fin n → Fin n → ℝ) (r : ℕ) (Λ : ℝ) : Prop :=
  ∃ u : Fin r → Fin n → ℝ,
    ∀ x : Fin n → ℝ, (∑ i : Fin n, x i = 0) →
      (∀ j : Fin r, ∑ i : Fin n, u j i * x i = 0) →
      quadForm A x ≤ Λ * ∑ i : Fin n, (x i) ^ 2

/-- `λ_{r+1}^⊥(A) ≤ Λ` implies `λ_{r+2}(A) ≤ Λ` (adding `1_n` as the `(r+1)`-st constraint). -/
theorem centeredEigenvalueLe_to_eigenvalueLe {n : ℕ} (A : Fin n → Fin n → ℝ) (r : ℕ) (Λ : ℝ)
    (h : CenteredEigenvalueLe A r Λ) : EigenvalueLe A (r + 1) Λ := by
  rcases h with ⟨u, hu⟩
  refine ⟨Fin.snoc u (fun _ => (1 : ℝ)), ?_⟩
  intro x hx
  have hsum : ∑ i : Fin n, x i = 0 := by
    have hlast := hx (Fin.last r)
    simpa [Fin.snoc_last] using hlast
  have horth : ∀ j : Fin r, ∑ i : Fin n, u j i * x i = 0 := by
    intro j
    have hj := hx j.castSucc
    simpa [Fin.snoc_castSucc] using hj
  exact hu x hsum horth

/-- **Hereditary Cauchy Interlacing for `λ_{r+1}(A) ≤ Λ`** onto any induced subgraph `G[U]`. -/
theorem eigenvalueLe_inducedFinGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (Λ : ℝ) (h : EigenvalueLe (adjMat G) r Λ) (U : Finset (Fin n)) :
    EigenvalueLe (adjMat (inducedFinGraph G U)) r Λ := by
  classical
  rcases h with ⟨u, hu⟩
  refine ⟨fun j i => u j (embedFin U i), ?_⟩
  intro y hy
  let x : Fin n → ℝ := fun v =>
    if hv : v ∈ U then y ((U.orderIsoOfFin rfl).symm ⟨v, hv⟩) else 0
  have hx_embed : ∀ i : Fin U.card, x (embedFin U i) = y i := by
    intro i
    have hmem : embedFin U i ∈ U := embedFin_mem U i
    dsimp [x]
    rw [dif_pos hmem]
    have hinv : (U.orderIsoOfFin rfl).symm ⟨embedFin U i, hmem⟩ = i := by
      apply (U.orderIsoOfFin rfl).injective
      ext; simp [embedFin]
    rw [hinv]
  have hx_zero : ∀ v : Fin n, v ∉ U → x v = 0 := by
    intro v hv; dsimp [x]; rw [dif_neg hv]
  have hx_orth : ∀ j : Fin r, ∑ v : Fin n, u j v * x v = 0 := by
    intro j
    calc ∑ v : Fin n, u j v * x v
        = ∑ v ∈ U, u j v * x v := by
          rw [← Finset.sum_subset (Finset.subset_univ U)]
          intro v _ hv; rw [hx_zero v hv, mul_zero]
      _ = ∑ i : Fin U.card, u j (embedFin U i) * x (embedFin U i) := by
          conv_lhs => rw [← liftSubset_univ U]
          unfold liftSubset; rw [Finset.sum_map]
      _ = ∑ i : Fin U.card, u j (embedFin U i) * y i :=
          Finset.sum_congr rfl (fun i _ => by rw [hx_embed i])
      _ = 0 := hy j
  have hx_sq : ∑ v : Fin n, (x v) ^ 2 = ∑ i : Fin U.card, (y i) ^ 2 := by
    calc ∑ v : Fin n, (x v) ^ 2
        = ∑ v ∈ U, (x v) ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ U)]
          intro v _ hv; rw [hx_zero v hv]; norm_num
      _ = ∑ i : Fin U.card, (x (embedFin U i)) ^ 2 := by
          conv_lhs => rw [← liftSubset_univ U]
          unfold liftSubset; rw [Finset.sum_map]
      _ = ∑ i : Fin U.card, (y i) ^ 2 :=
          Finset.sum_congr rfl (fun i _ => by rw [hx_embed i])
  have hx_quad : quadForm (adjMat G) x = quadForm (adjMat (inducedFinGraph G U)) y := by
    unfold quadForm
    have hinner : ∀ v : Fin n, ∑ w : Fin n, x v * adjMat G v w * x w =
        ∑ w ∈ U, x v * adjMat G v w * x w := by
      intro v
      rw [← Finset.sum_subset (Finset.subset_univ U)]
      intro w _ hw; rw [hx_zero w hw, mul_zero]
    simp_rw [hinner]
    calc ∑ v : Fin n, ∑ w ∈ U, x v * adjMat G v w * x w
        = ∑ v ∈ U, ∑ w ∈ U, x v * adjMat G v w * x w := by
          rw [← Finset.sum_subset (Finset.subset_univ U)]
          intro v _ hv
          exact Finset.sum_eq_zero (fun w _ => by rw [hx_zero v hv, zero_mul, zero_mul])
      _ = ∑ i : Fin U.card, ∑ j : Fin U.card,
            x (embedFin U i) * adjMat G (embedFin U i) (embedFin U j) * x (embedFin U j) := by
          conv_lhs => rw [← liftSubset_univ U]
          unfold liftSubset
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact Finset.sum_map _ _ _
      _ = ∑ i : Fin U.card, ∑ j : Fin U.card,
            y i * adjMat (inducedFinGraph G U) i j * y j := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [hx_embed i, hx_embed j]; rfl
  rw [← hx_quad, ← hx_sq]
  exact hu x hx_orth

/-- Hereditary Cauchy interlacing for `λ_2(A) ≤ Λ` onto any induced subgraph `G[U]`. -/
theorem secondEigenvalueLe_inducedFinGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Λ : ℝ) (h : SecondEigenvalueLe (adjMat G) Λ) (U : Finset (Fin n)) :
    SecondEigenvalueLe (adjMat (inducedFinGraph G U)) Λ :=
  eigenvalueLe_inducedFinGraph G 1 Λ h U

/-- **Mathlib Real Symmetric Spectral Theorem Bridge (`Matrix.IsHermitian.eigenvectorBasis`).**
For any real symmetric matrix `A : Fin m → Fin m → ℝ`, extracts an orthonormal eigenbasis
`v : Fin m → Fin m → ℝ` and real eigenvalues `μ : Fin m → ℝ` satisfying orthonormality,
Parseval, eigenvector action `matVec A (v j) = μ j • v j`, quadratic-form diagonalization,
and residual norm identity `‖(A - I) x‖² = ∑ j (μ j - 1)² ⟨v j, x⟩²`. -/
theorem symm_spectral_decomp {m : ℕ} (A : Fin m → Fin m → ℝ) (hAsymm : IsSymmMat A) :
    ∃ (μ : Fin m → ℝ) (v : Fin m → Fin m → ℝ),
      (∀ i j : Fin m, ∑ k : Fin m, v i k * v j k = if i = j then 1 else 0) ∧
      (∀ x : Fin m → ℝ, ∑ j : Fin m, (∑ k : Fin m, v j k * x k) ^ 2 = ∑ k : Fin m, (x k) ^ 2) ∧
      (∀ x : Fin m → ℝ, ∀ k : Fin m, x k = ∑ j : Fin m, (∑ l : Fin m, v j l * x l) * v j k) ∧
      (∀ j : Fin m, ∀ k : Fin m, matVec A (v j) k = μ j * v j k) ∧
      (∀ x : Fin m → ℝ, quadForm A x = ∑ j : Fin m, μ j * (∑ k : Fin m, v j k * x k) ^ 2) ∧
      (∀ x : Fin m → ℝ, ∑ k : Fin m, (matVec A x k - x k) ^ 2 =
        ∑ j : Fin m, (μ j - 1) ^ 2 * (∑ l : Fin m, v j l * x l) ^ 2) := by
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of A
  have hH : M.IsHermitian := by
    ext i j
    simp [M, Matrix.conjTranspose_apply, hAsymm i j]
  let b := hH.eigenvectorBasis
  let μ : Fin m → ℝ := hH.eigenvalues
  let v : Fin m → Fin m → ℝ := fun j k => (b j).ofLp k
  have horth : ∀ i j : Fin m, ∑ k : Fin m, v i k * v j k = if i = j then 1 else 0 := by
    intro i j
    have h1 := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [PiLp.inner_apply] at h1
    have h2 : ∑ k : Fin m, inner ℝ ((b i).ofLp k) ((b j).ofLp k) = ∑ k : Fin m, v i k * v j k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [v, mul_comm]
    linarith [h1, h2]
  have hrepr : ∀ x : Fin m → ℝ, ∀ k : Fin m,
      x k = ∑ j : Fin m, (∑ l : Fin m, v j l * x l) * v j k := by
    intro x k
    let xe : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
    have hsum := b.sum_repr' xe
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z.ofLp k) hsum
    simp only [xe, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hk
    rw [← hk]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp [v, mul_comm]
  have hparseval : ∀ x : Fin m → ℝ,
      ∑ j : Fin m, (∑ k : Fin m, v j k * x k) ^ 2 = ∑ k : Fin m, (x k) ^ 2 := by
    intro x
    let c : Fin m → ℝ := fun j => ∑ l : Fin m, v j l * x l
    have h1 : ∑ k : Fin m, (x k) ^ 2 =
        ∑ k : Fin m, ∑ j : Fin m, ∑ j' : Fin m, c j * c j' * (v j k * v j' k) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hrepr x k, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j' _ => by dsimp [c]; ring)
    rw [h1, Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∑ j' : Fin m, ∑ k : Fin m, c j * c j' * (v j k * v j' k) =
        ∑ j' : Fin m, c j * c j' * (if j = j' then 1 else 0) := by
      refine Finset.sum_congr rfl (fun j' _ => ?_)
      rw [← Finset.mul_sum, horth j j']
    rw [hinner]
    simp [c, sq]
  have heig : ∀ j : Fin m, ∀ k : Fin m, matVec A (v j) k = μ j * v j k := by
    intro j k
    have hmv := hH.mulVec_eigenvectorBasis j
    have hk := congrFun hmv k
    simpa [M, Matrix.mulVec, dotProduct, matVec, v, μ, Pi.smul_apply, smul_eq_mul] using hk
  have hmatVec_exp : ∀ x : Fin m → ℝ, ∀ k : Fin m,
      matVec A x k = ∑ j : Fin m, μ j * (∑ l : Fin m, v j l * x l) * v j k := by
    intro x k
    let c : Fin m → ℝ := fun j => ∑ l : Fin m, v j l * x l
    calc matVec A x k
        = ∑ l : Fin m, A k l * (∑ j : Fin m, c j * v j l) := by
          unfold matVec; exact Finset.sum_congr rfl (fun l _ => by rw [hrepr x l])
      _ = ∑ l : Fin m, ∑ j : Fin m, c j * (A k l * v j l) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ j : Fin m, c j * matVec A (v j) k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => by rw [← Finset.mul_sum]; rfl)
      _ = ∑ j : Fin m, μ j * c j * v j k := by
          refine Finset.sum_congr rfl (fun j _ => by rw [heig j k]; ring)
  have hquad : ∀ x : Fin m → ℝ,
      quadForm A x = ∑ j : Fin m, μ j * (∑ k : Fin m, v j k * x k) ^ 2 := by
    intro x
    let c : Fin m → ℝ := fun j => ∑ l : Fin m, v j l * x l
    rw [quadForm_eq_sum_matVec]
    calc ∑ k : Fin m, x k * matVec A x k
        = ∑ k : Fin m, ∑ j : Fin m, μ j * c j * (v j k * x k) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [hmatVec_exp x k, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by dsimp [c]; ring)
      _ = ∑ j : Fin m, μ j * c j * (∑ k : Fin m, v j k * x k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => by rw [← Finset.mul_sum])
      _ = ∑ j : Fin m, μ j * (c j) ^ 2 := by
          refine Finset.sum_congr rfl (fun j _ => by dsimp [c]; ring)
  have hres : ∀ x : Fin m → ℝ,
      ∑ k : Fin m, (matVec A x k - x k) ^ 2 =
        ∑ j : Fin m, (μ j - 1) ^ 2 * (∑ l : Fin m, v j l * x l) ^ 2 := by
    intro x
    let d : Fin m → ℝ := fun j => (μ j - 1) * (∑ l : Fin m, v j l * x l)
    have hdiff : ∀ k : Fin m, matVec A x k - x k = ∑ j : Fin m, d j * v j k := by
      intro k
      rw [hmatVec_exp x k, hrepr x k, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by dsimp [d]; ring)
    have h1 : ∑ k : Fin m, (matVec A x k - x k) ^ 2 =
        ∑ k : Fin m, ∑ j : Fin m, ∑ j' : Fin m, d j * d j' * (v j k * v j' k) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hdiff k, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j' _ => by ring)
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∑ j' : Fin m, ∑ k : Fin m, d j * d j' * (v j k * v j' k) =
        ∑ j' : Fin m, d j * d j' * (if j = j' then 1 else 0) := by
      refine Finset.sum_congr rfl (fun j' _ => ?_)
      rw [← Finset.mul_sum, horth j j']
    rw [hinner]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp [d]; ring
  exact ⟨μ, v, horth, hparseval, hrepr, heig, hquad, hres⟩

/-- **Courant–Fischer Spectral Counting Theorem:**
If `EigenvalueLe A r Λ` holds, then in ANY orthonormal eigenbasis `(μ, v)` of `A`,
at most `r` eigenvalues strictly exceed `Λ`. -/
theorem card_eigenvalues_gt_le {m r : ℕ} (A : Fin m → Fin m → ℝ)
    (Λ : ℝ) (hE : EigenvalueLe A r Λ)
    (μ : Fin m → ℝ) (v : Fin m → Fin m → ℝ)
    (horth : ∀ i j : Fin m, ∑ k : Fin m, v i k * v j k = if i = j then 1 else 0)
    (hquad : ∀ x : Fin m → ℝ, quadForm A x = ∑ j : Fin m, μ j * (∑ k : Fin m, v j k * x k) ^ 2) :
    (Finset.univ.filter (fun j : Fin m => Λ < μ j)).card ≤ r := by
  classical
  rcases hE with ⟨u, hu⟩
  set S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => Λ < μ j)
  by_contra hgt
  push Not at hgt
  -- Linear map L : (Fin S.card → ℝ) →ₗ[ℝ] (Fin r → ℝ) measuring ⟨u_t, ∑_{j ∈ S} c_j v_j⟩
  let emb := embedFin S
  let L : (Fin S.card → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun c t => ∑ a : Fin S.card, c a * (∑ k : Fin m, u t k * v (emb a) k)
      map_add' := fun c₁ c₂ => by
        ext t; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun α c => by
        ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hle
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨c₁, c₂, hLeq, hne⟩
  let c : Fin S.card → ℝ := fun a => c₁ a - c₂ a
  have hc_ne : ∃ a : Fin S.card, c a ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; ext a; linarith [hall a]
  have hLc : ∀ t : Fin r, L c t = 0 := by
    intro t
    have hsub : L (c₁ - c₂) = 0 := by rw [map_sub, hLeq, sub_self]
    exact congrFun hsub t
  let x : Fin m → ℝ := fun k => ∑ a : Fin S.card, c a * v (emb a) k
  have hx_orth : ∀ t : Fin r, ∑ k : Fin m, u t k * x k = 0 := by
    intro t
    have h1 : ∑ k : Fin m, u t k * x k = L c t := by
      dsimp [x, L]
      calc ∑ k : Fin m, u t k * ∑ a : Fin S.card, c a * v (emb a) k
          = ∑ k : Fin m, ∑ a : Fin S.card, c a * (u t k * v (emb a) k) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
        _ = ∑ a : Fin S.card, c a * ∑ k : Fin m, u t k * v (emb a) k := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
    rw [h1, hLc t]
  have hcoeff : ∀ j : Fin m, ∑ k : Fin m, v j k * x k =
      ∑ a : Fin S.card, c a * (if j = emb a then 1 else 0) := by
    intro j
    calc ∑ k : Fin m, v j k * x k
        = ∑ k : Fin m, ∑ a : Fin S.card, c a * (v j k * v (emb a) k) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          dsimp [x]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun a _ => by ring)
      _ = ∑ a : Fin S.card, c a * ∑ k : Fin m, v j k * v (emb a) k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ a : Fin S.card, c a * (if j = emb a then 1 else 0) := by
          exact Finset.sum_congr rfl (fun a _ => by rw [horth j (emb a)])
  have hcoeff_in : ∀ a : Fin S.card, ∑ k : Fin m, v (emb a) k * x k = c a := by
    intro a
    rw [hcoeff (emb a)]
    have hsimp : ∀ b : Fin S.card,
        c b * (if emb a = emb b then (1 : ℝ) else 0) = if b = a then c b else 0 := by
      intro b
      by_cases hba : b = a
      · subst hba; simp
      · have hne' : emb a ≠ emb b := fun h => hba (emb.injective h).symm
        simp [hba, hne']
    simp only [hsimp, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcoeff_out : ∀ j : Fin m, j ∉ S → ∑ k : Fin m, v j k * x k = 0 := by
    intro j hj
    rw [hcoeff j]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    have hne' : j ≠ emb a := fun heq => hj (heq ▸ embedFin_mem S a)
    simp [hne']
  have hx_sq : ∑ k : Fin m, (x k) ^ 2 = ∑ a : Fin S.card, (c a) ^ 2 := by
    calc ∑ k : Fin m, (x k) ^ 2
        = ∑ k : Fin m, ∑ a : Fin S.card, ∑ b : Fin S.card, c a * c b * (v (emb a) k * v (emb b) k) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          dsimp [x]; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun b _ => by ring)
      _ = ∑ a : Fin S.card, ∑ b : Fin S.card, c a * c b * (if emb a = emb b then 1 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun b _ => by rw [← Finset.mul_sum, horth (emb a) (emb b)])
      _ = ∑ a : Fin S.card, (c a) ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          have hsimp : ∀ b : Fin S.card,
              c a * c b * (if emb a = emb b then (1 : ℝ) else 0) = if b = a then (c a) ^ 2 else 0 := by
            intro b
            by_cases hba : b = a
            · subst hba; simp [sq]
            · have hne' : emb a ≠ emb b := fun h => hba (emb.injective h).symm
              simp [hba, hne']
          simp only [hsimp, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hx_quad : quadForm A x = ∑ a : Fin S.card, μ (emb a) * (c a) ^ 2 := by
    rw [hquad x]
    calc ∑ j : Fin m, μ j * (∑ k : Fin m, v j k * x k) ^ 2
        = ∑ j ∈ S, μ j * (∑ k : Fin m, v j k * x k) ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          intro j _ hj; rw [hcoeff_out j hj]; norm_num
      _ = ∑ a : Fin S.card, μ (emb a) * (∑ k : Fin m, v (emb a) k * x k) ^ 2 := by
          calc ∑ j ∈ S, μ j * (∑ k : Fin m, v j k * x k) ^ 2
              = ∑ j ∈ Finset.univ.map emb, μ j * (∑ k : Fin m, v j k * x k) ^ 2 :=
                congrArg (fun T => ∑ j ∈ T, μ j * (∑ k : Fin m, v j k * x k) ^ 2) (liftSubset_univ S).symm
            _ = ∑ a : Fin S.card, μ (emb a) * (∑ k : Fin m, v (emb a) k * x k) ^ 2 :=
                Finset.sum_map _ _ _
      _ = ∑ a : Fin S.card, μ (emb a) * (c a) ^ 2 :=
          Finset.sum_congr rfl (fun a _ => by rw [hcoeff_in a])
  -- Strict inequality: ∑ μ (emb a) (c a)^2 > Λ ∑ (c a)^2 contradicts hu x hx_orth
  have hstrict : Λ * ∑ a : Fin S.card, (c a) ^ 2 < ∑ a : Fin S.card, μ (emb a) * (c a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum ?_ ?_
    · intro a _
      have hgt_a : Λ < μ (emb a) := (Finset.mem_filter.mp (embedFin_mem S a)).2
      exact mul_le_mul_of_nonneg_right hgt_a.le (sq_nonneg _)
    · rcases hc_ne with ⟨a0, ha0⟩
      refine ⟨a0, Finset.mem_univ a0, ?_⟩
      have hgt_a : Λ < μ (emb a0) := (Finset.mem_filter.mp (embedFin_mem S a0)).2
      exact mul_lt_mul_of_pos_right hgt_a (sq_pos_of_ne_zero ha0)
  have hle := hu x hx_orth
  rw [hx_sq, hx_quad] at hle
  linarith

end ClassicalEigenvalues

/-! ## Section 2: Lemma 2.1 — Exact Lower Degree Floor `δ_low ≡ 0` & Layer-Cake Bound -/

section Lemma2_1_Variance

/-- Normalized degree deviation `Z_v := d_v / d̄ - 1` on `G' = ([m], E')`. -/
noncomputable def degZ {m : ℕ} (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj] (v : Fin m) : ℝ :=
  (degIn G' Finset.univ v : ℝ) / (((m : ℝ) - 1) * combDensity G' Finset.univ) - 1

/-- Normalized degree variance `Var(d / d̄) := (1 / m) ∑_{v} Z_v^2`. -/
noncomputable def degVar {m : ℕ} (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj] : ℝ :=
  (∑ v : Fin m, (degZ G' v) ^ 2) / (m : ℝ)

/-- Upper degree tail `μ(t) := (1 / m) |{v : Z_v > t}|`. -/
noncomputable def degTail {m : ℕ} (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj] (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun v : Fin m => t < degZ G' v)).card : ℝ) / (m : ℝ)

/-- Chain-rule derivative for `(f s) ^ p` at a point where `0 < f x`. -/
lemma hasDerivAt_rpow_const_of_pos {f : ℝ → ℝ} {f' x p : ℝ}
    (hf : HasDerivAt f f' x) (hpos : 0 < f x) :
    HasDerivAt (fun s => (f s) ^ p) (p * (f x) ^ (p - 1) * f') x := by
  have hev : ∀ᶠ s in nhds x, (f s) ^ p = Real.exp (Real.log (f s) * p) := by
    filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hpos)] with s hs
    exact Real.rpow_def_of_pos hs p
  have hderiv : HasDerivAt (fun s => Real.exp (Real.log (f s) * p))
      (Real.exp (Real.log (f x) * p) * (f' / f x * p)) x :=
    ((hf.log hpos.ne').mul_const p).exp
  refine (hderiv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← Real.rpow_def_of_pos hpos]
  have hsplit : (f x) ^ p = (f x) ^ (p - 1) * f x := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  rw [hsplit]; field_simp [hpos.ne']

/-- Elementary Bernoulli inequality: `(1 + t)^{1 / E} ≤ 1 + t / E` for `t ≥ 0` and `E ≥ 1`. -/
lemma rpow_one_div_le_one_add_div {t E : ℝ} (ht : 0 ≤ t) (hE : 1 ≤ E) :
    (1 + t) ^ (1 / E) ≤ 1 + t / E := by
  have hE_pos : 0 < E := by linarith
  have hbase : 0 ≤ 1 + t / E := by positivity
  -- Prove 1 + t ≤ (1 + t / E)^E by monotonicity of f(x) = (1 + x)^E - 1 - E x on [0, ∞)
  have hbern : 1 + t ≤ (1 + t / E) ^ E := by
    let f : ℝ → ℝ := fun x => (1 + x) ^ E - 1 - E * x
    have hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (E * ((1 + x) ^ (E - 1) - 1)) x := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith
      have d1 : HasDerivAt (fun s : ℝ => (1 + s) ^ E) (E * (1 + x) ^ (E - 1)) x := by
        have hinner : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by
          have := (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
          refine this.congr_deriv ?_; ring
        have hcomp := hasDerivAt_rpow_const_of_pos (p := E) hinner h1x
        refine hcomp.congr_deriv ?_; ring
      have d2 : HasDerivAt (fun _s : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x (1 : ℝ)
      have d3 : HasDerivAt (fun s : ℝ => E * s) E x := by
        simpa using (hasDerivAt_id x).const_mul E
      refine ((d1.fun_sub d2).fun_sub d3).congr_deriv ?_; ring
    have hmono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        exact (hderiv x hx0).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        rw [(hderiv x hx0).deriv]
        have hge1 : (1 : ℝ) ≤ (1 + x) ^ (E - 1) :=
          Real.one_le_rpow (by linarith) (by linarith)
        exact mul_nonneg hE_pos.le (by linarith)
    have hf0 : f 0 = 0 := by simp [f]
    have hft : f 0 ≤ f (t / E) := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity)) (by positivity)
    rw [hf0] at hft
    dsimp [f] at hft
    have hcancel : E * (t / E) = t := mul_div_cancel₀ t hE_pos.ne'
    linarith
  have hrpow := Real.rpow_le_rpow (by linarith) hbern (by positivity : 0 ≤ 1 / E)
  rw [← Real.rpow_mul hbase, mul_one_div_cancel hE_pos.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- Exact edge-deletion identity for removing a single vertex `v`:
`2 e(V \ {v}) + 2 deg(v) = 2 e(V)`. -/
lemma doubleEdgeCount_erase {m : ℕ} (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj] (v : Fin m) :
    doubleEdgeCount G' (Finset.univ.erase v) + 2 * degIn G' Finset.univ v =
      doubleEdgeCount G' Finset.univ := by
  classical
  have hsplit : doubleEdgeCount G' Finset.univ =
      degIn G' Finset.univ v + ∑ u ∈ Finset.univ.erase v, degIn G' Finset.univ u := by
    unfold doubleEdgeCount
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have hstep : ∀ u ∈ Finset.univ.erase v,
      degIn G' Finset.univ u =
        degIn G' (Finset.univ.erase v) u + (if G'.Adj u v then 1 else 0) := by
    intro u _
    unfold degIn
    have h1 : Finset.univ.filter (fun w => G'.Adj u w) =
        (if G'.Adj u v then {v} else ∅) ∪ (Finset.univ.erase v).filter (fun w => G'.Adj u w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_erase]
      by_cases hwv : w = v
      · subst hwv; split_ifs with h <;> simp [h]
      · split_ifs <;> simp [hwv]
    rw [h1, Finset.card_union_of_disjoint]
    · split_ifs <;> simp [add_comm]
    · rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hne : w ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hw2).1).1
      split_ifs at hw1
      · exact hne (Finset.mem_singleton.mp hw1)
      · exact Finset.notMem_empty w hw1
  have hsum_adj : ∑ u ∈ Finset.univ.erase v, (if G'.Adj u v then 1 else 0) =
      degIn G' Finset.univ v := by
    unfold degIn
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨_, hadj⟩; exact (G'.adj_comm _ _).mp hadj
    · intro hadj; exact ⟨(G'.ne_of_adj hadj).symm, (G'.adj_comm _ _).mp hadj⟩
  have hsum_eq : ∑ u ∈ Finset.univ.erase v, degIn G' Finset.univ u =
      doubleEdgeCount G' (Finset.univ.erase v) + degIn G' Finset.univ v := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hsum_adj]
    rfl
  omega

/-- Mean zero identity `∑ v : Fin m, degZ G' v = 0`. -/
lemma sum_degZ_eq_zero {m : ℕ} (hm : 2 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    (hp'_pos : 0 < combDensity G' Finset.univ) :
    ∑ v : Fin m, degZ G' v = 0 := by
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set dbar : ℝ := ((m : ℝ) - 1) * combDensity G' Finset.univ
  have hdbar_pos : 0 < dbar := mul_pos hm1_pos hp'_pos
  have hsum_deg : ∑ v : Fin m, (degIn G' Finset.univ v : ℝ) = (m : ℝ) * dbar := by
    have h1 : (∑ v : Fin m, (degIn G' Finset.univ v : ℝ)) = (doubleEdgeCount G' Finset.univ : ℝ) := by
      unfold doubleEdgeCount; push_cast; rfl
    rw [h1]
    dsimp [dbar, combDensity]
    rw [Fintype.card_fin]
    field_simp [hm1_pos.ne', (by linarith : (m : ℝ) ≠ 0)]
  unfold degZ
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_deg, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, mul_div_cancel_right₀ _ hdbar_pos.ne', sub_self]

/-- **Lemma 2.1(1) (Exact Lower Degree Floor `δ_low ≡ 0`).**
For every `m ≥ 2`, `E ≥ 1`, and graph `G'` obeying `(AC)` with `p' > 0`,
every vertex obeys `degZ G' v > -1 / (2 E)`. -/
theorem lemma2_1_deg_lower_floor {m : ℕ} (hm : 2 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {E : ℝ} (hE : 1 ≤ E)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ E) (v : Fin m) :
    -1 / (2 * E) < degZ G' v := by
  have hE_pos : 0 < E := by linarith
  rcases Nat.eq_or_lt_of_le hm with rfl | hm3
  · -- m = 2: positive density forces G' = K_2, so degZ = 0 > -1/(2E)
    have hde_pos : 0 < doubleEdgeCount G' Finset.univ := by
      unfold combDensity at hp'_pos
      have hden : (0 : ℝ) < (2 : ℝ) * ((2 : ℝ) - 1) := by norm_num
      have hcast : (0 : ℝ) < (doubleEdgeCount G' Finset.univ : ℝ) := by
        rw [Finset.card_univ, Fintype.card_fin] at hp'_pos
        exact (div_pos_iff_of_pos_right hden).mp hp'_pos
      exact_mod_cast hcast
    have hex_adj : ∃ a b : Fin 2, G'.Adj a b := by
      by_contra hno; push Not at hno
      have h0 : doubleEdgeCount G' Finset.univ = 0 := by
        unfold doubleEdgeCount degIn
        refine Finset.sum_eq_zero (fun a _ => ?_)
        simp [hno a]
      omega
    rcases hex_adj with ⟨a, b, hab⟩
    have hne : a ≠ b := G'.ne_of_adj hab
    have hdeg1 : ∀ u : Fin 2, degIn G' Finset.univ u = 1 := by
      intro u
      have hu : u = a ∨ u = b := by omega
      unfold degIn
      rcases hu with hua | hub
      · rw [hua]
        have hfilt : Finset.univ.filter (fun w : Fin 2 => G'.Adj a w) = {b} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro haw; have := G'.ne_of_adj haw; omega
          · rintro rfl; exact hab
        rw [hfilt]; simp
      · rw [hub]
        have hfilt : Finset.univ.filter (fun w : Fin 2 => G'.Adj b w) = {a} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hbw; have := G'.ne_of_adj hbw; omega
          · rintro rfl; exact (G'.adj_comm _ _).mp hab
        rw [hfilt]; simp
    have hd_eq1 : combDensity G' Finset.univ = 1 := by
      unfold combDensity doubleEdgeCount
      rw [Finset.sum_congr rfl (fun u _ => hdeg1 u)]
      simp; norm_num
    unfold degZ
    rw [hdeg1 v, hd_eq1]
    have hpos : (0 : ℝ) < 1 / (2 * E) := by positivity
    have hneg : -1 / (2 * E) = -(1 / (2 * E)) := by ring
    norm_num; linarith
  · -- m ≥ 3: apply (AC) to S = univ.erase v (|S| = m - 1 ≥ 2)
    have hS_card : (Finset.univ.erase v).card = m - 1 := by simp
    have hS_ge2 : 2 ≤ (Finset.univ.erase v).card := by omega
    have hcap := hac (Finset.univ.erase v) (Finset.subset_univ _) hS_ge2
    rw [Finset.card_univ, Fintype.card_fin, hS_card] at hcap
    have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hcast_m1] at hcap
    have hdel_nat := doubleEdgeCount_erase G' v
    have hdel : (doubleEdgeCount G' (Finset.univ.erase v) : ℝ) +
        2 * (degIn G' Finset.univ v : ℝ) = (doubleEdgeCount G' Finset.univ : ℝ) := by
      exact_mod_cast hdel_nat
    have hde_eq : (doubleEdgeCount G' Finset.univ : ℝ) =
        (m : ℝ) * ((m : ℝ) - 1) * combDensity G' Finset.univ := by
      unfold combDensity; rw [Finset.card_univ, Fintype.card_fin]
      field_simp [hm1_pos.ne', (by linarith : (m : ℝ) ≠ 0)]
    have hrat_eq : (m : ℝ) / ((m : ℝ) - 1) = 1 + 1 / ((m : ℝ) - 1) := by
      field_simp [hm1_pos.ne']; ring
    have hpow_le : ((m : ℝ) / ((m : ℝ) - 1)) ^ (1 / E) ≤ 1 + 1 / (((m : ℝ) - 1) * E) := by
      rw [hrat_eq]
      have h := rpow_one_div_le_one_add_div (by positivity : 0 ≤ 1 / ((m : ℝ) - 1)) hE
      have heq : 1 / ((m : ℝ) - 1) / E = 1 / (((m : ℝ) - 1) * E) := div_div _ _ _
      linarith
    set dbar : ℝ := ((m : ℝ) - 1) * combDensity G' Finset.univ
    have hdbar_pos : 0 < dbar := mul_pos hm1_pos hp'_pos
    have hcap2 : (m : ℝ) * dbar - 2 * (degIn G' Finset.univ v : ℝ) ≤
        ((m : ℝ) - 2) * dbar * (1 + 1 / (((m : ℝ) - 1) * E)) := by
      have h1 : combDensity G' Finset.univ * ((m : ℝ) / ((m : ℝ) - 1)) ^ (1 / E) *
          (((m : ℝ) - 1) * (((m : ℝ) - 1) - 1)) ≤
          combDensity G' Finset.univ * (1 + 1 / (((m : ℝ) - 1) * E)) *
          (((m : ℝ) - 1) * (((m : ℝ) - 1) - 1)) := by
        have hfac : 0 ≤ ((m : ℝ) - 1) * (((m : ℝ) - 1) - 1) := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hp'_pos.le) hfac
      have h2 : combDensity G' Finset.univ * (1 + 1 / (((m : ℝ) - 1) * E)) *
          (((m : ℝ) - 1) * (((m : ℝ) - 1) - 1)) =
          ((m : ℝ) - 2) * dbar * (1 + 1 / (((m : ℝ) - 1) * E)) := by dsimp [dbar]; ring
      have h3 : (doubleEdgeCount G' Finset.univ : ℝ) = (m : ℝ) * dbar := by dsimp [dbar]; linarith
      linarith
    have hdiv := div_le_div_of_nonneg_right hcap2 (by positivity : 0 ≤ 2 * dbar)
    have hlhs : ((m : ℝ) * dbar - 2 * (degIn G' Finset.univ v : ℝ)) / (2 * dbar) =
        (m : ℝ) / 2 - (degIn G' Finset.univ v : ℝ) / dbar := by field_simp [hdbar_pos.ne']
    have hrhs : ((m : ℝ) - 2) * dbar * (1 + 1 / (((m : ℝ) - 1) * E)) / (2 * dbar) =
        (m : ℝ) / 2 - 1 + ((m : ℝ) - 2) / (2 * (((m : ℝ) - 1) * E)) := by
      field_simp [hdbar_pos.ne', hm1_pos.ne', hE_pos.ne']
    rw [hlhs, hrhs] at hdiv
    have hstrict : ((m : ℝ) - 2) / (2 * (((m : ℝ) - 1) * E)) < 1 / (2 * E) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    unfold degZ
    change -1 / (2 * E) < (degIn G' Finset.univ v : ℝ) / dbar - 1
    rw [neg_div]
    linarith

/-- **Lemma 2.1(2) (Subset Sum & `L_1` Bound).** -/
lemma lemma2_1_subset_sum_le {m : ℕ} (hm : 2 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {E : ℝ} (hE : 1 ≤ E)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ E) (B : Finset (Fin m)) :
    (∑ v ∈ B, degZ G' v) / (m : ℝ) ≤ (1 - (B.card : ℝ) / (m : ℝ)) / (2 * E) := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hsum0 := sum_degZ_eq_zero hm G' hp'_pos
  have hsplit : ∑ v ∈ B, degZ G' v + ∑ v ∈ Finset.univ \ B, degZ G' v = 0 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    exact hsum0
  have hneg : ∑ v ∈ Finset.univ \ B, (-degZ G' v) ≤
      ((Finset.univ \ B).card : ℝ) * (1 / (2 * E)) := by
    calc ∑ v ∈ Finset.univ \ B, (-degZ G' v)
        ≤ ∑ _v ∈ Finset.univ \ B, (1 / (2 * E)) := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          have h := lemma2_1_deg_lower_floor hm G' hE hp'_pos hac v
          have hneg1 : -1 / (2 * E) = -(1 / (2 * E)) := by ring
          linarith
      _ = ((Finset.univ \ B).card : ℝ) * (1 / (2 * E)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ \ B).card : ℝ) = (m : ℝ) - (B.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by simpa using Finset.card_le_univ B)]
  have hsumB : ∑ v ∈ B, degZ G' v = ∑ v ∈ Finset.univ \ B, (-degZ G' v) := by
    rw [Finset.sum_neg_distrib]; linarith
  rw [← hsumB, hcard] at hneg
  have hdiv := div_le_div_of_nonneg_right hneg hm_r.le
  have hrhs : ((m : ℝ) - (B.card : ℝ)) * (1 / (2 * E)) / (m : ℝ) =
      (1 - (B.card : ℝ) / (m : ℝ)) / (2 * E) := by field_simp [hm_r.ne']
  linarith

/-- Helper: indicator integral `∫ t in b₀..M, (if t < z then 2 t else 0) = max z b₀ ^ 2 - b₀ ^ 2`
for `b₀ ≤ M` and `z ≤ M`. -/
lemma integral_two_mul_ite_lt {b₀ M z : ℝ} (hbM : b₀ ≤ M) (hzM : z ≤ M) :
    IntervalIntegrable (fun t : ℝ => if t < z then 2 * t else 0) MeasureTheory.volume b₀ M ∧
    (∫ t in b₀..M, (if t < z then 2 * t else 0)) =
      if b₀ < z then z ^ 2 - b₀ ^ 2 else 0 := by
  by_cases hbz : b₀ < z
  · -- Split [b₀, M] = [b₀, z] ∪ [z, M]
    have hae_ne : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ z := by
      rw [MeasureTheory.ae_iff]; simp
    have hcont1 : IntervalIntegrable (fun t : ℝ => 2 * t) MeasureTheory.volume b₀ z :=
      (continuous_const.mul continuous_id).intervalIntegrable b₀ z
    have hcongr1 : (fun t : ℝ => if t < z then 2 * t else 0) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc b₀ z)]
        (fun t : ℝ => 2 * t) := by
      filter_upwards [MeasureTheory.ae_restrict_of_ae hae_ne,
        MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t hne hmem
      rw [Set.uIoc_of_le hbz.le] at hmem
      have hlt : t < z := lt_of_le_of_ne hmem.2 hne
      simp [hlt]
    have hint1 : IntervalIntegrable (fun t : ℝ => if t < z then 2 * t else 0) MeasureTheory.volume b₀ z :=
      hcont1.congr_ae hcongr1.symm
    have hcongr2 : (fun t : ℝ => if t < z then 2 * t else 0) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc z M)]
        (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t hmem
      rw [Set.uIoc_of_le hzM] at hmem
      simp [not_lt.mpr hmem.1.le]
    have hint2 : IntervalIntegrable (fun t : ℝ => if t < z then 2 * t else 0) MeasureTheory.volume z M :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hcongr2.symm
    refine ⟨hint1.trans hint2, ?_⟩
    rw [if_pos hbz, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hi1 : (∫ t in b₀..z, (if t < z then 2 * t else 0)) = ∫ t in b₀..z, (2 * t) :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards [hae_ne] with t hne ht
        rw [Set.uIoc_of_le hbz.le] at ht
        simp [lt_of_le_of_ne ht.2 hne])
    have hi2 : (∫ t in z..M, (if t < z then 2 * t else 0)) = 0 := by
      calc (∫ t in z..M, (if t < z then 2 * t else 0))
          = ∫ _t in z..M, (0 : ℝ) := intervalIntegral.integral_congr_ae (by
              filter_upwards with t ht
              rw [Set.uIoc_of_le hzM] at ht
              simp [not_lt.mpr ht.1.le])
        _ = 0 := intervalIntegral.integral_zero
    have hftc : (∫ t in b₀..z, (2 * t)) = z ^ 2 - b₀ ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ 2) ?_ hcont1
      intro x _
      simpa using hasDerivAt_pow 2 x
    rw [hi1, hi2, hftc, add_zero]
  · -- z ≤ b₀: integrand vanishes everywhere on (b₀, M]
    have hzb : z ≤ b₀ := not_lt.mp hbz
    have hcongr : (fun t : ℝ => if t < z then 2 * t else 0) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc b₀ M)]
        (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t hmem
      rw [Set.uIoc_of_le hbM] at hmem
      simp [not_lt.mpr (le_trans hzb hmem.1.le)]
    refine ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr_ae hcongr.symm, ?_⟩
    rw [if_neg hbz]
    calc (∫ t in b₀..M, (if t < z then 2 * t else 0))
        = ∫ _t in b₀..M, (0 : ℝ) := intervalIntegral.integral_congr_ae (by
            filter_upwards with t ht
            rw [Set.uIoc_of_le hbM] at ht
            simp [not_lt.mpr (le_trans hzb ht.1.le)])
      _ = 0 := intervalIntegral.integral_zero

/-- **Lemma 2.1(3) (Finite-Interval Truncated Layer-Cake Variance Bound).**
For every `b₀ > 0` and every finite cutoff `M_hi ≥ b₀` with `∀ v, degZ G' v ≤ M_hi`:
`degVar G' ≤ 1 / (4 E^2) + b₀ / (2 E) + ∫ t in b₀..M_hi, 2 * t * degTail G' t`. -/
theorem lemma2_1_layer_cake {m : ℕ} (hm : 2 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {E b₀ M_hi : ℝ} (hE : 1 ≤ E) (hb₀ : 0 < b₀) (hbM : b₀ ≤ M_hi)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ E)
    (hM_hi : ∀ v : Fin m, degZ G' v ≤ M_hi) :
    IntervalIntegrable (fun t : ℝ => 2 * t * degTail G' t) MeasureTheory.volume b₀ M_hi ∧
    degVar G' ≤ 1 / (4 * E ^ 2) + b₀ / (2 * E) + ∫ t in b₀..M_hi, 2 * t * degTail G' t := by
  classical
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hE_pos : 0 < E := by linarith
  -- Express 2 t * degTail G' t as (1/m) * ∑ v, (if t < Z_v then 2 t else 0)
  have htail_eq : ∀ t : ℝ, 2 * t * degTail G' t =
      (1 / (m : ℝ)) * ∑ v : Fin m, (if t < degZ G' v then 2 * t else 0) := by
    intro t
    unfold degTail
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have hint_v : ∀ v : Fin m,
      IntervalIntegrable (fun t : ℝ => if t < degZ G' v then 2 * t else 0) MeasureTheory.volume b₀ M_hi :=
    fun v => (integral_two_mul_ite_lt hbM (hM_hi v)).1
  have hint_sum : IntervalIntegrable
      (fun t : ℝ => ∑ v : Fin m, (if t < degZ G' v then 2 * t else 0)) MeasureTheory.volume b₀ M_hi := by
    have h := IntervalIntegrable.sum Finset.univ (fun v _ => hint_v v)
    exact h.congr (fun t _ => by simp)
  have hint_tail : IntervalIntegrable (fun t : ℝ => 2 * t * degTail G' t) MeasureTheory.volume b₀ M_hi := by
    have h1 := hint_sum.const_mul (1 / (m : ℝ))
    exact h1.congr (fun t _ => (htail_eq t).symm)
  refine ⟨hint_tail, ?_⟩
  -- Compute exact integral value
  have hint_val : (∫ t in b₀..M_hi, 2 * t * degTail G' t) =
      (∑ v : Fin m, (if b₀ < degZ G' v then (degZ G' v) ^ 2 - b₀ ^ 2 else 0)) / (m : ℝ) := by
    have hcongr : (∫ t in b₀..M_hi, 2 * t * degTail G' t) =
        ∫ t in b₀..M_hi, (1 / (m : ℝ)) * ∑ v : Fin m, (if t < degZ G' v then 2 * t else 0) :=
      intervalIntegral.integral_congr (fun t _ => htail_eq t)
    rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun v _ => hint_v v)]
    have hterm : ∑ v : Fin m, (∫ t in b₀..M_hi, if t < degZ G' v then 2 * t else 0) =
        ∑ v : Fin m, (if b₀ < degZ G' v then (degZ G' v) ^ 2 - b₀ ^ 2 else 0) :=
      Finset.sum_congr rfl (fun v _ => (integral_two_mul_ite_lt hbM (hM_hi v)).2)
    rw [hterm]; ring
  rw [hint_val]
  -- Bound L_1 := (1/m) ∑_{Z_v > 0} Z_v ≤ 1/(2E)
  let Bpos : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => 0 < degZ G' v)
  have hL1_pos : (∑ v ∈ Bpos, degZ G' v) / (m : ℝ) ≤ 1 / (2 * E) := by
    have h1 := lemma2_1_subset_sum_le hm G' hE hp'_pos hac Bpos
    have h2 : (1 - (Bpos.card : ℝ) / (m : ℝ)) / (2 * E) ≤ 1 / (2 * E) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ (Bpos.card : ℝ) / (m : ℝ) := by positivity
      linarith
    linarith
  have hL1_neg : (∑ v ∈ Finset.univ \ Bpos, (-degZ G' v)) / (m : ℝ) ≤ 1 / (2 * E) := by
    have hsum0 := sum_degZ_eq_zero hm G' hp'_pos
    have hsplit : ∑ v ∈ Bpos, degZ G' v + ∑ v ∈ Finset.univ \ Bpos, degZ G' v = 0 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Bpos)]
      exact hsum0
    have heq : ∑ v ∈ Finset.univ \ Bpos, (-degZ G' v) = ∑ v ∈ Bpos, degZ G' v := by
      rw [Finset.sum_neg_distrib]; linarith
    rw [heq]; exact hL1_pos
  -- Split ∑ v, Z_v^2 into Bpos and univ \ Bpos
  have hsplit_sq : ∑ v : Fin m, (degZ G' v) ^ 2 =
      ∑ v ∈ Bpos, (degZ G' v) ^ 2 + ∑ v ∈ Finset.univ \ Bpos, (degZ G' v) ^ 2 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Bpos)]
  have hneg_sq : (∑ v ∈ Finset.univ \ Bpos, (degZ G' v) ^ 2) / (m : ℝ) ≤ 1 / (4 * E ^ 2) := by
    have hsum_le : ∑ v ∈ Finset.univ \ Bpos, (degZ G' v) ^ 2 ≤
        (1 / (2 * E)) * ∑ v ∈ Finset.univ \ Bpos, (-degZ G' v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun v hv => ?_)
      have hle0 : degZ G' v ≤ 0 := by
        have hv' : v ∉ Bpos := (Finset.mem_sdiff.mp hv).2
        simp only [Bpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv'
        exact hv'
      have hlo := lemma2_1_deg_lower_floor hm G' hE hp'_pos hac v
      have hneg1 : -1 / (2 * E) = -(1 / (2 * E)) := by ring
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hsum_le hm_r.le
    rw [mul_div_assoc] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hL1_neg (by positivity : 0 ≤ 1 / (2 * E))
    have h4 : (1 / (2 * E)) * (1 / (2 * E)) = 1 / (4 * E ^ 2) := by ring
    linarith
  have hpos_sq : (∑ v ∈ Bpos, (degZ G' v) ^ 2) / (m : ℝ) ≤
      b₀ / (2 * E) +
      (∑ v : Fin m, (if b₀ < degZ G' v then (degZ G' v) ^ 2 - b₀ ^ 2 else 0)) / (m : ℝ) := by
    have hpt : ∀ v ∈ Bpos, (degZ G' v) ^ 2 ≤
        b₀ * degZ G' v + (if b₀ < degZ G' v then (degZ G' v) ^ 2 - b₀ ^ 2 else 0) := by
      intro v hv
      have hpos : 0 < degZ G' v := (Finset.mem_filter.mp hv).2
      split_ifs with hgt
      · nlinarith
      · push Not at hgt; nlinarith
    have htail_sub : ∑ v ∈ Bpos, (if b₀ < degZ G' v then (degZ G' v) ^ 2 - b₀ ^ 2 else 0) =
        ∑ v : Fin m, (if b₀ < degZ G' v then (degZ G' v) ^ 2 - b₀ ^ 2 else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ Bpos)]
      intro v _ hv
      simp only [Bpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      rw [if_neg (by linarith)]
    have hsum_le : ∑ v ∈ Bpos, (degZ G' v) ^ 2 ≤
        b₀ * ∑ v ∈ Bpos, degZ G' v +
        ∑ v : Fin m, (if b₀ < degZ G' v then (degZ G' v) ^ 2 - b₀ ^ 2 else 0) := by
      rw [← htail_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hpt
    have hdiv := div_le_div_of_nonneg_right hsum_le hm_r.le
    rw [add_div, mul_div_assoc] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hL1_pos hb₀.le
    have hEq : b₀ * (1 / (2 * E)) = b₀ / (2 * E) := by ring
    linarith
  unfold degVar
  rw [hsplit_sq, add_div]
  linarith

end Lemma2_1_Variance

/-! ## Section 3: Lemma 2.2 — Discrete Master Inequality `(DMI)` & Over-Cancellation `(OC)` -/

section Lemma2_2_DMI

/-- Number of `x`-subsets of `R` containing a fixed element `v ∈ R` equals `C(|R| - 1, x - 1)`. -/
lemma card_powersetCard_mem {α : Type*} [DecidableEq α] (R : Finset α) {v : α} (hv : v ∈ R)
    {x : ℕ} (hx : 1 ≤ x) :
    ((R.powersetCard x).filter (fun X => v ∈ X)).card = Nat.choose (R.card - 1) (x - 1) := by
  have hbij : ((R.powersetCard x).filter (fun X => v ∈ X)).card =
      ((R.erase v).powersetCard (x - 1)).card := by
    refine Finset.card_bij (fun X _ => X.erase v) ?_ ?_ ?_
    · intro X hX
      rcases Finset.mem_filter.mp hX with ⟨hXp, hvX⟩
      rcases Finset.mem_powersetCard.mp hXp with ⟨hXR, hXc⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v hXR, ?_⟩
      rw [Finset.card_erase_of_mem hvX, hXc]
    · intro X₁ hX₁ X₂ hX₂ heq
      have hv₁ := (Finset.mem_filter.mp hX₁).2
      have hv₂ := (Finset.mem_filter.mp hX₂).2
      rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq]
    · intro Y hY
      rcases Finset.mem_powersetCard.mp hY with ⟨hYR, hYc⟩
      have hvY : v ∉ Y := fun h => (Finset.mem_erase.mp (hYR h)).1 rfl
      refine ⟨insert v Y, ?_, Finset.erase_insert hvY⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self v Y⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwY
        · exact hv
        · exact Finset.erase_subset v R (hYR hwY)
      · rw [Finset.card_insert_of_notMem hvY, hYc]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv]

/-- Number of `x`-subsets of `R` containing two distinct elements `u, v ∈ R`. -/
lemma card_powersetCard_mem_pair {α : Type*} [DecidableEq α] (R : Finset α)
    {u v : α} (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) {x : ℕ} :
    ((R.powersetCard x).filter (fun X => u ∈ X ∧ v ∈ X)).card =
      if 2 ≤ x then Nat.choose (R.card - 2) (x - 2) else 0 := by
  split_ifs with hx2
  · have hv' : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hbij : ((R.powersetCard x).filter (fun X => u ∈ X ∧ v ∈ X)).card =
        (((R.erase u).erase v).powersetCard (x - 2)).card := by
      refine Finset.card_bij (fun X _ => (X.erase u).erase v) ?_ ?_ ?_
      · intro X hX
        rcases Finset.mem_filter.mp hX with ⟨hXp, huX, hvX⟩
        rcases Finset.mem_powersetCard.mp hXp with ⟨hXR, hXc⟩
        have hvXu : v ∈ X.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvX⟩
        refine Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hXR), ?_⟩
        rw [Finset.card_erase_of_mem hvXu, Finset.card_erase_of_mem huX, hXc]; omega
      · intro X₁ hX₁ X₂ hX₂ heq
        rcases (Finset.mem_filter.mp hX₁).2 with ⟨hu₁, hv₁⟩
        rcases (Finset.mem_filter.mp hX₂).2 with ⟨hu₂, hv₂⟩
        have hv₁' : v ∈ X₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv₁⟩
        have hv₂' : v ∈ X₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv₂⟩
        have h1 : X₁.erase u = X₂.erase u := by
          rw [← Finset.insert_erase hv₁', ← Finset.insert_erase hv₂', heq]
        rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, h1]
      · intro Y hY
        rcases Finset.mem_powersetCard.mp hY with ⟨hYR, hYc⟩
        have hvY : v ∉ Y := fun h => (Finset.mem_erase.mp (hYR h)).1 rfl
        have huY : u ∉ Y := fun h => (Finset.mem_erase.mp (Finset.erase_subset v _ (hYR h))).1 rfl
        have huY' : u ∉ insert v Y := by
          simp only [Finset.mem_insert, not_or]; exact ⟨huv, huY⟩
        refine ⟨insert u (insert v Y), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.mem_insert_self u _, Finset.mem_insert_of_mem (Finset.mem_insert_self v _)⟩
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw1
            · exact hu
            · rcases Finset.mem_insert.mp hw1 with rfl | hwY
              · exact hv
              · exact Finset.erase_subset u R (Finset.erase_subset v _ (hYR hwY))
          · rw [Finset.card_insert_of_notMem huY', Finset.card_insert_of_notMem hvY, hYc]; omega
        · rw [Finset.erase_insert huY', Finset.erase_insert hvY]
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu]
    rw [show R.card - 1 - 1 = R.card - 2 by omega]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro X hXp hboth
    have hXc : X.card = x := (Finset.mem_powersetCard.mp hXp).2
    have h2 : ({u, v} : Finset α) ⊆ X := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hboth.1
      · rw [Finset.mem_singleton.mp hw']; exact hboth.2
    have hcard2 : ({u, v} : Finset α).card = 2 := Finset.card_pair huv
    have := Finset.card_le_card h2
    omega

/-- Binomial ratio helper 1: `(C(r - 1, x - 1) : ℝ) = (x / r) * C(r, x)`. -/
lemma choose_sub_one_cast {r x : ℕ} (hx : 1 ≤ x) (hxr : x ≤ r) :
    (Nat.choose (r - 1) (x - 1) : ℝ) = ((x : ℝ) / (r : ℝ)) * (Nat.choose r x : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hnat : r * Nat.choose (r - 1) (x - 1) = x * Nat.choose r x := by
    have h := Nat.add_one_mul_choose_eq (r - 1) (x - 1)
    rw [show r - 1 + 1 = r by omega, show x - 1 + 1 = x by omega] at h
    linarith
  have hcast : (r : ℝ) * (Nat.choose (r - 1) (x - 1) : ℝ) = (x : ℝ) * (Nat.choose r x : ℝ) := by
    exact_mod_cast hnat
  rw [show ((x : ℝ) / (r : ℝ)) * (Nat.choose r x : ℝ) = ((x : ℝ) * (Nat.choose r x : ℝ)) / (r : ℝ) by ring]
  rw [eq_div_iff hr_pos.ne']
  linarith

/-- Binomial ratio helper 2: pair inclusion count equals `(x(x-1)/(r(r-1))) * C(r, x)`. -/
lemma choose_sub_two_cast {r x : ℕ} (hr : 2 ≤ r) (hxr : x ≤ r) :
    ((if 2 ≤ x then Nat.choose (r - 2) (x - 2) else 0 : ℕ) : ℝ) =
      ((x : ℝ) * ((x : ℝ) - 1) / ((r : ℝ) * ((r : ℝ) - 1))) * (Nat.choose r x : ℝ) := by
  have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : 0 < (r : ℝ) * ((r : ℝ) - 1) := by nlinarith
  split_ifs with hx2
  · have h1 := choose_sub_one_cast (r := r) (x := x) (by omega) hxr
    have h2 := choose_sub_one_cast (r := r - 1) (x := x - 1) (by omega) (by omega)
    have hsub_r : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hsub_x : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
    have h2' : (Nat.choose (r - 2) (x - 2) : ℝ) =
        (((x : ℝ) - 1) / ((r : ℝ) - 1)) * (Nat.choose (r - 1) (x - 1) : ℝ) := by
      rw [show r - 2 = (r - 1) - 1 by omega, show x - 2 = (x - 1) - 1 by omega, h2, hsub_r, hsub_x]
    rw [h2', h1]
    field_simp [(by linarith : (r : ℝ) ≠ 0), (by linarith : (r : ℝ) - 1 ≠ 0)]
  · have hx01 : x = 0 ∨ x = 1 := by omega
    rcases hx01 with rfl | rfl <;> simp

/-- Helper: exact `powersetCard` average identity for `Lemma 2.2(1)`. -/
lemma dmi_powerset_avg {m : ℕ} (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    (B : Finset (Fin m)) (_hB_le : B.card ≤ m - 2)
    (x : ℕ) (hx1 : 1 ≤ x) (hxr : x ≤ m - B.card - 1) :
    let R : Finset (Fin m) := Finset.univ \ B
    let r : ℕ := m - B.card
    let s : ℝ := (x : ℝ) / (r : ℝ)
    let Iadj : Fin m → Fin m → ℝ := fun u v => if G'.Adj u v then 1 else 0
    let d1 : ℝ := ∑ u ∈ B, ∑ v ∈ B, Iadj u v
    let d2a : ℝ := ∑ u ∈ B, ∑ v ∈ R, Iadj u v
    let d2b : ℝ := ∑ u ∈ R, ∑ v ∈ B, Iadj u v
    let d3 : ℝ := ∑ u ∈ R, ∑ v ∈ R, Iadj u v
    ∑ X ∈ R.powersetCard x, (doubleEdgeCount G' (B ∪ X) : ℝ) =
      (Nat.choose r x : ℝ) *
        (d1 + s * (d2a + d2b) + ((x : ℝ) * ((x : ℝ) - 1) / ((r : ℝ) * ((r : ℝ) - 1))) * d3) := by
  classical
  intro R r s Iadj d1 d2a d2b d3
  have hr_ge2 : 2 ≤ r := by dsimp [r]; omega
  have hR_card : R.card = r := by
    dsimp [R, r]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
  have hdouble_eq : ∀ S : Finset (Fin m), (doubleEdgeCount G' S : ℝ) = ∑ u ∈ S, ∑ v ∈ S, Iadj u v := by
    intro S; unfold doubleEdgeCount degIn; push_cast
    refine Finset.sum_congr rfl (fun u _ => ?_)
    dsimp [Iadj]; rw [Finset.sum_boole]
  have hpt : ∀ X ∈ R.powersetCard x, (doubleEdgeCount G' (B ∪ X) : ℝ) =
      d1 + (∑ u ∈ B, ∑ v ∈ R, if v ∈ X then Iadj u v else 0) +
           (∑ u ∈ R, ∑ v ∈ B, if u ∈ X then Iadj u v else 0) +
           (∑ u ∈ R, ∑ v ∈ R, if u ∈ X ∧ v ∈ X then Iadj u v else 0) := by
    intro X hXp
    have hXR : X ⊆ R := (Finset.mem_powersetCard.mp hXp).1
    have hBX : Disjoint B X := Disjoint.mono_right hXR Finset.disjoint_sdiff
    rw [hdouble_eq (B ∪ X), Finset.sum_union hBX]
    have hrow : ∀ u, ∑ v ∈ B ∪ X, Iadj u v = ∑ v ∈ B, Iadj u v + ∑ v ∈ X, Iadj u v :=
      fun u => Finset.sum_union hBX
    simp_rw [hrow, Finset.sum_add_distrib]
    have h2a : ∑ u ∈ B, ∑ v ∈ X, Iadj u v = ∑ u ∈ B, ∑ v ∈ R, if v ∈ X then Iadj u v else 0 := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      symm
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hXR]
    have h2b : ∑ u ∈ X, ∑ v ∈ B, Iadj u v = ∑ u ∈ R, ∑ v ∈ B, if u ∈ X then Iadj u v else 0 := by
      have hpull : ∀ u ∈ R, (∑ v ∈ B, if u ∈ X then Iadj u v else 0) =
          if u ∈ X then ∑ v ∈ B, Iadj u v else 0 := fun u _ => by split_ifs <;> simp
      symm
      rw [Finset.sum_congr rfl hpull, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hXR]
    have h3 : ∑ u ∈ X, ∑ v ∈ X, Iadj u v = ∑ u ∈ R, ∑ v ∈ R, if u ∈ X ∧ v ∈ X then Iadj u v else 0 := by
      have hstep : ∀ u ∈ R, (∑ v ∈ R, if u ∈ X ∧ v ∈ X then Iadj u v else 0) =
          if u ∈ X then ∑ v ∈ X, Iadj u v else 0 := by
        intro u _
        by_cases huX : u ∈ X
        · simp only [huX, true_and, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hXR]
        · simp [huX]
      symm
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hXR]
    rw [h2a, h2b, h3]; dsimp [d1]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have ht1 : ∑ _X ∈ R.powersetCard x, d1 = (Nat.choose r x : ℝ) * d1 := by
    rw [Finset.sum_const, Finset.card_powersetCard, hR_card, nsmul_eq_mul]
  have ht2a : ∑ X ∈ R.powersetCard x, ∑ u ∈ B, ∑ v ∈ R, (if v ∈ X then Iadj u v else 0) =
      (Nat.choose r x : ℝ) * (s * d2a) := by
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ B,
        ∑ X ∈ R.powersetCard x, ∑ v ∈ R, (if v ∈ X then Iadj u v else 0) =
        (Nat.choose r x : ℝ) * s * ∑ v ∈ R, Iadj u v := by
      intro u _
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_powersetCard_mem R hv hx1, hR_card,
          choose_sub_one_cast hx1 (show x ≤ r by omega)]
      dsimp [s]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; dsimp [d2a]; ring
  have ht2b : ∑ X ∈ R.powersetCard x, ∑ u ∈ R, ∑ v ∈ B, (if u ∈ X then Iadj u v else 0) =
      (Nat.choose r x : ℝ) * (s * d2b) := by
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ R,
        ∑ X ∈ R.powersetCard x, ∑ v ∈ B, (if u ∈ X then Iadj u v else 0) =
        (Nat.choose r x : ℝ) * s * ∑ v ∈ B, Iadj u v := by
      intro u hu
      have hpull : ∀ X ∈ R.powersetCard x,
          ∑ v ∈ B, (if u ∈ X then Iadj u v else 0) = if u ∈ X then ∑ v ∈ B, Iadj u v else 0 := by
        intro X _; split_ifs <;> simp
      rw [Finset.sum_congr rfl hpull, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_powersetCard_mem R hu hx1, hR_card,
          choose_sub_one_cast hx1 (show x ≤ r by omega)]
      dsimp [s]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; dsimp [d2b]; ring
  have ht3 : ∑ X ∈ R.powersetCard x, ∑ u ∈ R, ∑ v ∈ R, (if u ∈ X ∧ v ∈ X then Iadj u v else 0) =
      (Nat.choose r x : ℝ) * (((x : ℝ) * ((x : ℝ) - 1) / ((r : ℝ) * ((r : ℝ) - 1))) * d3) := by
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ R,
        ∑ X ∈ R.powersetCard x, ∑ v ∈ R, (if u ∈ X ∧ v ∈ X then Iadj u v else 0) =
        (Nat.choose r x : ℝ) * ((x : ℝ) * ((x : ℝ) - 1) / ((r : ℝ) * ((r : ℝ) - 1))) *
          ∑ v ∈ R, Iadj u v := by
      intro u hu
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      by_cases huv : u = v
      · subst huv; simp [Iadj]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_powersetCard_mem_pair R hu hv huv, hR_card,
            choose_sub_two_cast hr_ge2 (show x ≤ r by omega)]
        ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; dsimp [d3]; ring
  rw [ht1, ht2a, ht2b, ht3]; ring

/-- **Lemma 2.2(1) (Exact Discrete Retained-`e_1` Master Inequality `(DMI)`).** -/
theorem lemma2_2_discrete_master_ineq {m : ℕ} (hm : 3 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {E : ℝ} (hE : 0 < E)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ E)
    (B : Finset (Fin m)) (hB_pos : 1 ≤ B.card) (hB_le : B.card ≤ m - 2)
    (x : ℕ) (hx1 : 1 ≤ x) (hxr : x ≤ m - B.card - 1) :
    let k : ℕ := B.card
    let r : ℕ := m - k
    let β : ℝ := (k : ℝ) / (m : ℝ)
    let b : ℝ := (∑ v ∈ B, degZ G' v) / (k : ℝ)
    let s : ℝ := (x : ℝ) / (r : ℝ)
    let γ : ℝ := ((k : ℝ) + (x : ℝ)) / (m : ℝ)
    let Δ_disc : ℝ := s * (1 - s) / ((r : ℝ) - 1) - γ * (1 - γ) / ((m : ℝ) - 1)
    (1 - s) * β * (2 * s * b - (1 - s) * β) ≤ γ ^ 2 * (γ ^ (-(1 / E)) - 1) + Δ_disc := by
  classical
  intro k r β b s γ Δ_disc
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hr_ge2 : 2 ≤ r := by dsimp [r, k]; omega
  have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; positivity
  set R : Finset (Fin m) := Finset.univ \ B
  have hR_card : R.card = r := by
    dsimp [R, r, k]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
  have hch_pos : (0 : ℝ) < (Nat.choose r x : ℝ) := by
    exact_mod_cast Nat.choose_pos (show x ≤ r by omega)
  set p' : ℝ := combDensity G' Finset.univ
  set dbar : ℝ := ((m : ℝ) - 1) * p'
  have hdbar_pos : 0 < dbar := mul_pos hm1_pos hp'_pos
  have hmdbar_pos : 0 < (m : ℝ) * dbar := mul_pos hm_pos hdbar_pos
  let Iadj : Fin m → Fin m → ℝ := fun u v => if G'.Adj u v then 1 else 0
  set d1 : ℝ := ∑ u ∈ B, ∑ v ∈ B, Iadj u v
  set d2a : ℝ := ∑ u ∈ B, ∑ v ∈ R, Iadj u v
  set d2b : ℝ := ∑ u ∈ R, ∑ v ∈ B, Iadj u v
  set d3 : ℝ := ∑ u ∈ R, ∑ v ∈ R, Iadj u v
  have hd1_nonneg : 0 ≤ d1 := Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => by dsimp [Iadj]; split_ifs <;> norm_num))
  have hd2_symm : d2b = d2a := by
    dsimp [d2a, d2b, Iadj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    simp [G'.adj_comm]
  have hdouble_eq : ∀ S : Finset (Fin m), (doubleEdgeCount G' S : ℝ) = ∑ u ∈ S, ∑ v ∈ S, Iadj u v := by
    intro S; unfold doubleEdgeCount degIn; push_cast
    refine Finset.sum_congr rfl (fun u _ => ?_)
    dsimp [Iadj]; rw [Finset.sum_boole]
  have htot_eq : d1 + d2a + d2b + d3 = (m : ℝ) * dbar := by
    have h1 : (doubleEdgeCount G' Finset.univ : ℝ) = (m : ℝ) * dbar := by
      dsimp [dbar, p', combDensity]; rw [Fintype.card_fin]
      field_simp [hm_pos.ne', hm1_pos.ne']
    rw [← h1, hdouble_eq Finset.univ]
    have hunion : Finset.univ = B ∪ R := (Finset.union_sdiff_of_subset (Finset.subset_univ B)).symm
    have hdisj : Disjoint B R := Finset.disjoint_sdiff
    have hrow : ∀ u : Fin m, ∑ v : Fin m, Iadj u v = ∑ v ∈ B, Iadj u v + ∑ v ∈ R, Iadj u v := by
      intro u; conv_lhs => rw [hunion]; rw [Finset.sum_union hdisj]
    simp_rw [hrow]
    conv_rhs => rw [hunion]
    rw [Finset.sum_union hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
    dsimp [d1, d2a, d2b, d3]; ring
  have hd3_le : d3 ≤ (m : ℝ) * dbar := by
    have hd2a0 : 0 ≤ d2a := Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => by dsimp [Iadj]; split_ifs <;> norm_num))
    linarith [htot_eq, hd2_symm, hd1_nonneg, hd2a0]
  have hB_deg : d1 + d2a = β * (1 + b) * ((m : ℝ) * dbar) := by
    have hsumB : d1 + d2a = ∑ u ∈ B, (degIn G' Finset.univ u : ℝ) := by
      dsimp [d1, d2a]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hunion : Finset.univ = B ∪ R := (Finset.union_sdiff_of_subset (Finset.subset_univ B)).symm
      rw [← Finset.sum_union Finset.disjoint_sdiff, ← hunion]
      unfold degIn; dsimp [Iadj]; rw [Finset.sum_boole]
    have hZ : ∑ u ∈ B, (degIn G' Finset.univ u : ℝ) = (k : ℝ) * (1 + b) * dbar := by
      have h1 : ∑ u ∈ B, degZ G' u = (k : ℝ) * b := by dsimp [b]; field_simp [hk_pos.ne']
      have h2 : ∑ u ∈ B, degZ G' u = (∑ u ∈ B, (degIn G' Finset.univ u : ℝ)) / dbar - (k : ℝ) := by
        unfold degZ
        change ∑ u ∈ B, ((degIn G' Finset.univ u : ℝ) / dbar - 1) = _
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h3 : (∑ u ∈ B, (degIn G' Finset.univ u : ℝ)) / dbar = (k : ℝ) * (1 + b) := by linarith
      exact (div_eq_iff hdbar_pos.ne').mp h3
    rw [hsumB, hZ]; dsimp [β]; field_simp [hm_pos.ne']
  have havg_eq := dmi_powerset_avg G' B hB_le x hx1 hxr
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hγ_lt1 : γ < 1 := by
    dsimp [γ]; rw [div_lt_one hm_pos]
    have : k + x < m := by dsimp [k]; omega
    exact_mod_cast this
  have havg_ub : ∑ X ∈ R.powersetCard x, (doubleEdgeCount G' (B ∪ X) : ℝ) ≤
      (Nat.choose r x : ℝ) * ((m : ℝ) * dbar * (γ ^ 2 * γ ^ (-(1 / E)) - γ * (1 - γ) / ((m : ℝ) - 1))) := by
    have hpt_ub : ∀ X ∈ R.powersetCard x, (doubleEdgeCount G' (B ∪ X) : ℝ) ≤
        (m : ℝ) * dbar * (γ ^ 2 * γ ^ (-(1 / E)) - γ * (1 - γ) / ((m : ℝ) - 1)) := by
      intro X hXp
      rcases Finset.mem_powersetCard.mp hXp with ⟨hXR, hXc⟩
      have hBX : Disjoint B X := Disjoint.mono_right hXR Finset.disjoint_sdiff
      have hcard : (B ∪ X).card = k + x := by rw [Finset.card_union_of_disjoint hBX, hXc]
      have h2 : 2 ≤ (B ∪ X).card := by rw [hcard]; dsimp [k]; omega
      have hcap := hac (B ∪ X) (Finset.subset_univ _) h2
      rw [Finset.card_univ, Fintype.card_fin, hcard, Nat.cast_add] at hcap
      have hkx : (k : ℝ) + (x : ℝ) = γ * (m : ℝ) := by dsimp [γ]; field_simp [hm_pos.ne']
      rw [hkx] at hcap
      have hrat : (m : ℝ) / (γ * (m : ℝ)) = γ⁻¹ := by field_simp [hm_pos.ne', hγ_pos.ne']
      rw [hrat, Real.inv_rpow hγ_pos.le, ← Real.rpow_neg hγ_pos.le] at hcap
      have hfac_eq : p' * γ ^ (-(1 / E)) * (γ * (m : ℝ) * (γ * (m : ℝ) - 1)) =
          (m : ℝ) * dbar * (γ ^ 2 - γ * (1 - γ) / ((m : ℝ) - 1)) * γ ^ (-(1 / E)) := by
        dsimp [dbar]; field_simp [hm1_pos.ne']; ring
      rw [hfac_eq] at hcap
      have hrpow_ge1 : (1 : ℝ) ≤ γ ^ (-(1 / E)) := by
        rw [Real.rpow_neg hγ_pos.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hγ_pos _)).mpr
          (Real.rpow_le_one hγ_pos.le hγ_lt1.le (by positivity))
      have hterm_nonneg : 0 ≤ γ * (1 - γ) / ((m : ℝ) - 1) := div_nonneg (by nlinarith) hm1_pos.le
      have hstep : (γ ^ 2 - γ * (1 - γ) / ((m : ℝ) - 1)) * γ ^ (-(1 / E)) ≤
          γ ^ 2 * γ ^ (-(1 / E)) - γ * (1 - γ) / ((m : ℝ) - 1) := by nlinarith
      exact le_trans hcap (by
        have := mul_le_mul_of_nonneg_left hstep hmdbar_pos.le; linarith)
    calc ∑ X ∈ R.powersetCard x, (doubleEdgeCount G' (B ∪ X) : ℝ)
        ≤ ∑ _X ∈ R.powersetCard x,
            ((m : ℝ) * dbar * (γ ^ 2 * γ ^ (-(1 / E)) - γ * (1 - γ) / ((m : ℝ) - 1))) :=
          Finset.sum_le_sum hpt_ub
      _ = (Nat.choose r x : ℝ) *
            ((m : ℝ) * dbar * (γ ^ 2 * γ ^ (-(1 / E)) - γ * (1 - γ) / ((m : ℝ) - 1))) := by
          rw [Finset.sum_const, Finset.card_powersetCard, hR_card, nsmul_eq_mul]
  have hineq : d1 + s * (d2a + d2b) + ((x : ℝ) * ((x : ℝ) - 1) / ((r : ℝ) * ((r : ℝ) - 1))) * d3 ≤
      (m : ℝ) * dbar * (γ ^ 2 * γ ^ (-(1 / E)) - γ * (1 - γ) / ((m : ℝ) - 1)) := by
    dsimp only at havg_eq
    rw [havg_eq] at havg_ub
    exact le_of_mul_le_mul_left havg_ub hch_pos
  have hxx : (x : ℝ) * ((x : ℝ) - 1) / ((r : ℝ) * ((r : ℝ) - 1)) = s ^ 2 - s * (1 - s) / ((r : ℝ) - 1) := by
    dsimp [s]; field_simp [hr_pos.ne', hr1_pos.ne']; ring
  have h1s_pos : 0 ≤ s * (1 - s) / ((r : ℝ) - 1) := by
    have hs0 : 0 ≤ s := by dsimp [s]; positivity
    have hs1 : s ≤ 1 := by
      dsimp [s]; rw [div_le_one hr_pos]; exact_mod_cast (show x ≤ r by omega)
    exact div_nonneg (mul_nonneg hs0 (by linarith)) hr1_pos.le
  have hlhs_lb : (m : ℝ) * dbar * (s ^ 2 + 2 * s * (1 - s) * β * (1 + b) - s * (1 - s) / ((r : ℝ) - 1)) ≤
      d1 + s * (d2a + d2b) + ((x : ℝ) * ((x : ℝ) - 1) / ((r : ℝ) * ((r : ℝ) - 1))) * d3 := by
    rw [hxx]
    have hid : d1 + s * (d2a + d2b) + s ^ 2 * d3 =
        s ^ 2 * (d1 + d2a + d2b + d3) + 2 * s * (1 - s) * (d1 + d2a) + (1 - s) ^ 2 * d1 := by
      rw [hd2_symm]; ring
    have hdrop1 : 0 ≤ (1 - s) ^ 2 * d1 := mul_nonneg (sq_nonneg _) hd1_nonneg
    have hdrop3 : (s * (1 - s) / ((r : ℝ) - 1)) * d3 ≤ (s * (1 - s) / ((r : ℝ) - 1)) * ((m : ℝ) * dbar) :=
      mul_le_mul_of_nonneg_left hd3_le h1s_pos
    rw [htot_eq, hB_deg] at hid
    linarith
  have hcomb := le_trans hlhs_lb hineq
  have hdiv := le_of_mul_le_mul_left hcomb hmdbar_pos
  have hγ_eq : γ = β + s * (1 - β) := by
    have hr_eq : (r : ℝ) = (m : ℝ) - (k : ℝ) := by dsimp [r, k]; exact Nat.cast_sub (by omega)
    dsimp [γ, β, s]; rw [hr_eq]; field_simp [hm_pos.ne', (show (m : ℝ) - (k : ℝ) ≠ 0 by linarith)]
  have hγ_sq : γ ^ 2 = s ^ 2 + 2 * s * (1 - s) * β + (1 - s) ^ 2 * β ^ 2 := by rw [hγ_eq]; ring
  dsimp [Δ_disc]
  linarith only [hdiv, hγ_sq]

/-- **Lemma 2.2(2) (Discrete Over-Cancellation `Δ_disc ≤ 0` for `m ≥ 40`, `β < 1/28`, `s ≤ 0.30`).** -/
lemma lemma2_2_over_cancellation {m k x : ℕ}
    (hm : 40 ≤ m) (hk1 : 1 ≤ k) (hβ_lt : (k : ℝ) / (m : ℝ) < 1 / 28)
    (hxr : x ≤ m - k - 1) (hs_le : (x : ℝ) / ((m - k : ℕ) : ℝ) ≤ 0.30) :
    let r : ℕ := m - k
    let s : ℝ := (x : ℝ) / (r : ℝ)
    let γ : ℝ := ((k : ℝ) + (x : ℝ)) / (m : ℝ)
    s * (1 - s) / ((r : ℝ) - 1) - γ * (1 - γ) / ((m : ℝ) - 1) ≤ 0 := by
  intro r s γ
  have hm_r : (40 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hk_lt : (k : ℝ) < (m : ℝ) / 28 := by
    have := (div_lt_iff₀ hm_pos).mp hβ_lt; linarith
  have hk_lt_m : k < m := by
    have : (k : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hr_eq : (r : ℝ) = (m : ℝ) - (k : ℝ) := by dsimp [r]; exact Nat.cast_sub hk_lt_m.le
  have hr_gt : (27 / 28 : ℝ) * (m : ℝ) < (r : ℝ) := by linarith
  have hr1_gt : (263 / 280 : ℝ) * (m : ℝ) < (r : ℝ) - 1 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hrx_pos : (0 : ℝ) < (r : ℝ) - (x : ℝ) := by
    have : x < r := by dsimp [r]; omega
    have : (x : ℝ) < (r : ℝ) := by exact_mod_cast this
    linarith
  have h1s : 1 - s = ((r : ℝ) - (x : ℝ)) / (r : ℝ) := by dsimp [s]; field_simp [hr_pos.ne']
  have h1γ : 1 - γ = ((r : ℝ) - (x : ℝ)) / (m : ℝ) := by
    dsimp [γ]; rw [hr_eq]; field_simp [hm_pos.ne']; ring
  -- Factor Δ_disc = (r - x) * (x / (r^2 (r - 1)) - (k + x) / (m^2 (m - 1)))
  have hfac : s * (1 - s) / ((r : ℝ) - 1) - γ * (1 - γ) / ((m : ℝ) - 1) =
      ((r : ℝ) - (x : ℝ)) *
        ((x : ℝ) / ((r : ℝ) ^ 2 * ((r : ℝ) - 1)) -
         ((k : ℝ) + (x : ℝ)) / ((m : ℝ) ^ 2 * ((m : ℝ) - 1))) := by
    rw [h1s, h1γ]; dsimp [s, γ]
    field_simp [hr_pos.ne', hr1_pos.ne', hm_pos.ne', hm1_pos.ne']
  rw [hfac]
  refine mul_nonpos_of_nonneg_of_nonpos hrx_pos.le ?_
  rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
  -- Equivalent to x * (m^2(m-1) - r^2(r-1)) ≤ k * r^2(r-1)
  have hpoly : (m : ℝ) ^ 2 * ((m : ℝ) - 1) - (r : ℝ) ^ 2 * ((r : ℝ) - 1) =
      (k : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 - (m : ℝ) - (r : ℝ)) := by
    rw [hr_eq]; ring
  have hquad_lt : (m : ℝ) ^ 2 + (m : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 - (m : ℝ) - (r : ℝ) < 3 * (m : ℝ) ^ 2 := by
    have hr_le : (r : ℝ) ≤ (m : ℝ) := by linarith
    nlinarith
  have hOC : (x : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 - (m : ℝ) - (r : ℝ)) ≤
      (r : ℝ) ^ 2 * ((r : ℝ) - 1) := by
    have hx_le : (x : ℝ) ≤ 0.30 * (r : ℝ) := (div_le_iff₀ hr_pos).mp hs_le
    have hnum_le : (x : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 - (m : ℝ) - (r : ℝ)) ≤
        (0.30 * (r : ℝ)) * (3 * (m : ℝ) ^ 2) := by
      have hpoly_pos : 0 < (m : ℝ) ^ 2 + (m : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 - (m : ℝ) - (r : ℝ) := by
        nlinarith
      exact mul_le_mul hx_le hquad_lt.le hpoly_pos.le (by positivity)
    have hrhs_lb : (0.90 : ℝ) * (m : ℝ) ^ 2 < (r : ℝ) * ((r : ℝ) - 1) := by
      have h1 : ((27 / 28 : ℝ) * (m : ℝ)) * ((263 / 280 : ℝ) * (m : ℝ)) < (r : ℝ) * ((r : ℝ) - 1) :=
        mul_lt_mul'' hr_gt hr1_gt (by positivity) (by positivity)
      nlinarith
    have hmul := mul_lt_mul_of_pos_left hrhs_lb hr_pos
    nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hOC hk_pos.le
  have hsub : (x : ℝ) * ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) - (x : ℝ) * ((r : ℝ) ^ 2 * ((r : ℝ) - 1)) =
      (k : ℝ) * ((x : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 - (m : ℝ) - (r : ℝ))) := by
    have := congrArg (fun z => (x : ℝ) * z) hpoly
    linarith [this]
  linarith only [hsub, hmul]

end Lemma2_2_DMI

/-! ## Section 4: Lemma 2.3 — Zero-Residual Two-Zone Ceiling Rounding (`m ≥ 40, E ≥ 50`) -/

section Lemma2_3_Tail

/-- Zone 1 tail envelope `Φ_1(E, t) = (28/27) (t/(1+t)) (1 + (5/6) (t/(1+t))^2)^{-E}`. -/
noncomputable def Phi1 (E t : ℝ) : ℝ :=
  (28 / 27 : ℝ) * (t / (1 + t)) * (1 + (5 / 6 : ℝ) * (t / (1 + t)) ^ 2) ^ (-E)

/-- Zone 2 tail envelope `Φ_2(E, t) = (1/2) (100 / (49 t + 75))^E`. -/
noncomputable def Phi2 (E t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (100 / (49 * t + 75)) ^ E

/-- `u_0(E) := 2 / (√E + 2)` (value of `t / (1 + t)` at `t = 2 / √E`). -/
noncomputable def u0_var (E : ℝ) : ℝ :=
  2 / (Real.sqrt E + 2)

/-- Helper: `u ↦ u * (1 + (5/6) u^2)^{-E}` is antitone on `[u_0(E), ∞)` for `E ≥ 50`. -/
lemma phi1_u_antitone {E : ℝ} (hE : 50 ≤ E) :
    AntitoneOn (fun u : ℝ => u * (1 + (5 / 6 : ℝ) * u ^ 2) ^ (-E)) (Set.Ici (u0_var E)) := by
  have hE_pos : 0 < E := by linarith
  have hsqE_gt : (7 : ℝ) < Real.sqrt E := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hu0_pos : 0 < u0_var E := by unfold u0_var; positivity
  let f : ℝ → ℝ := fun u => u * (1 + (5 / 6 : ℝ) * u ^ 2) ^ (-E)
  have hderiv : ∀ u : ℝ, 0 < u →
      HasDerivAt f
        ((1 + (5 / 6 : ℝ) * u ^ 2) ^ (-E - 1) * (1 - ((5 / 3 : ℝ) * E - 5 / 6) * u ^ 2)) u := by
    intro u hu
    have hbase_pos : 0 < 1 + (5 / 6 : ℝ) * u ^ 2 := by positivity
    have d_inner : HasDerivAt (fun s : ℝ => 1 + (5 / 6 : ℝ) * s ^ 2) ((5 / 3 : ℝ) * u) u := by
      have d1 := hasDerivAt_const u (1 : ℝ)
      have d2 : HasDerivAt (fun s : ℝ => (5 / 6 : ℝ) * s ^ 2) ((5 / 3 : ℝ) * u) u := by
        have := (hasDerivAt_pow 2 u).const_mul (5 / 6 : ℝ)
        refine this.congr_deriv ?_; ring
      refine (d1.fun_add d2).congr_deriv ?_; ring
    have d_rpow : HasDerivAt (fun s : ℝ => (1 + (5 / 6 : ℝ) * s ^ 2) ^ (-E))
        ((-E) * (1 + (5 / 6 : ℝ) * u ^ 2) ^ (-E - 1) * ((5 / 3 : ℝ) * u)) u :=
      hasDerivAt_rpow_const_of_pos (p := -E) d_inner hbase_pos
    have d_prod := (hasDerivAt_id' u).fun_mul d_rpow
    refine d_prod.congr_deriv ?_
    have hsplit : (1 + (5 / 6 : ℝ) * u ^ 2) ^ (-E) =
        (1 + (5 / 6 : ℝ) * u ^ 2) ^ (-E - 1) * (1 + (5 / 6 : ℝ) * u ^ 2) := by
      rw [← Real.rpow_add_one hbase_pos.ne']; congr 1; ring
    rw [hsplit]; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici (u0_var E)) ?_ ?_ ?_
  · intro u hu; exact (hderiv u (lt_of_lt_of_le hu0_pos hu)).continuousAt.continuousWithinAt
  · intro u hu
    have hu' : u0_var E ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
    exact (hderiv u (lt_of_lt_of_le hu0_pos hu')).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu' : u0_var E ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
    have hu_pos : 0 < u := lt_of_lt_of_le hu0_pos hu'
    rw [(hderiv u hu_pos).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by positivity) _) ?_
    -- Show ((5/3) E - 5/6) u^2 ≥ 1 using u ≥ 2 / (√E + 2) > 2 / (1.29 √E)
    have hden_lt : Real.sqrt E + 2 < 1.29 * Real.sqrt E := by linarith
    have hu_gt : 2 / (1.29 * Real.sqrt E) < u := by
      have h1 : 2 / (1.29 * Real.sqrt E) < u0_var E := by
        unfold u0_var; exact div_lt_div_of_pos_left (by norm_num) (by positivity) hden_lt
      linarith
    have hu2_gt : 4 / (1.6641 * E) < u ^ 2 := by
      have hsq : (2 / (1.29 * Real.sqrt E)) ^ 2 = 4 / (1.6641 * E) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hE_pos.le]; norm_num
      have hlt : (2 / (1.29 * Real.sqrt E)) ^ 2 < u ^ 2 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < 1.29 * Real.sqrt E)]
      linarith
    have hcoef_ge : 1.65 * E ≤ (5 / 3 : ℝ) * E - 5 / 6 := by linarith
    have hprod : (1.65 * E) * (4 / (1.6641 * E)) ≤ ((5 / 3 : ℝ) * E - 5 / 6) * u ^ 2 :=
      mul_le_mul hcoef_ge hu2_gt.le (by positivity) (by linarith)
    have hval : (1.65 * E) * (4 / (1.6641 * E)) = 6.6 / 1.6641 := by field_simp [hE_pos.ne']; ring
    linarith

/-- `Phi1 E` is antitone on `[2 / √E, ∞)` for `E ≥ 50`. -/
lemma Phi1_antitone {E : ℝ} (hE : 50 ≤ E) :
    AntitoneOn (Phi1 E) (Set.Ici (2 / Real.sqrt E)) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have hE_pos : 0 < E := by linarith
  have hsqE : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE_pos
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (by positivity) ht₁
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos h12
  have hu_ge : u0_var E ≤ t₁ / (1 + t₁) := by
    have heq : u0_var E = (2 / Real.sqrt E) / (1 + 2 / Real.sqrt E) := by
      unfold u0_var; field_simp [hsqE.ne']
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 2 / Real.sqrt E ≤ t₁ := ht₁
    nlinarith
  have hu_le : t₁ / (1 + t₁) ≤ t₂ / (1 + t₂) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hanti := phi1_u_antitone hE hu_ge (le_trans hu_ge hu_le) hu_le
  unfold Phi1
  have hmul := mul_le_mul_of_nonneg_left hanti (by norm_num : (0 : ℝ) ≤ 28 / 27)
  linarith

/-- `Phi2 E` is antitone on `[0, ∞)` for `E ≥ 0`. -/
lemma Phi2_antitone {E : ℝ} (hE : 0 ≤ E) :
    AntitoneOn (Phi2 E) (Set.Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have ht1_0 : 0 ≤ t₁ := Set.mem_Ici.mp ht₁
  have ht2_0 : 0 ≤ t₂ := Set.mem_Ici.mp ht₂
  unfold Phi2
  have hbase : 100 / (49 * t₂ + 75) ≤ 100 / (49 * t₁ + 75) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hpow := Real.rpow_le_rpow (div_nonneg (by norm_num) (by linarith)) hbase hE
  linarith

/-- Bridge inequality `Phi2 E 1 ≤ Phi1 E 1` for all `E ≥ 0`. -/
lemma Phi2_one_le_Phi1_one {E : ℝ} (hE : 0 ≤ E) : Phi2 E 1 ≤ Phi1 E 1 := by
  unfold Phi1 Phi2
  have h1 : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  have h2 : 100 / (49 * (1 : ℝ) + 75) = 25 / 31 := by norm_num
  have h3 : (1 + (5 / 6 : ℝ) * ((1 : ℝ) / (1 + 1)) ^ 2) ^ (-E) = (24 / 29 : ℝ) ^ E := by
    rw [show 1 + (5 / 6 : ℝ) * ((1 : ℝ) / (1 + 1)) ^ 2 = (24 / 29 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  rw [h2, h3, h1]
  have hpow : (25 / 31 : ℝ) ^ E ≤ (24 / 29 : ℝ) ^ E :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) hE
  have hpos : 0 ≤ (24 / 29 : ℝ) ^ E := Real.rpow_nonneg (by norm_num) E
  nlinarith

/-- Combined clean `(DMI) + (OC)` inequality without `let`-binding overhead. -/
lemma lemma2_2_clean_dmi {m : ℕ} (hm : 40 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {E : ℝ} (hE_pos : 0 < E)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ E)
    (B : Finset (Fin m)) (hk1 : 1 ≤ B.card) (hk_le : B.card ≤ m - 2)
    (hβ_lt : (B.card : ℝ) / (m : ℝ) < 1 / 28)
    (x : ℕ) (hx1 : 1 ≤ x) (hxr : x ≤ m - B.card - 1)
    (hs_le : (x : ℝ) / ((m - B.card : ℕ) : ℝ) ≤ 0.30) :
    let β : ℝ := (B.card : ℝ) / (m : ℝ)
    let b : ℝ := (∑ v ∈ B, degZ G' v) / (B.card : ℝ)
    let s : ℝ := (x : ℝ) / ((m - B.card : ℕ) : ℝ)
    let γ : ℝ := ((B.card : ℝ) + (x : ℝ)) / (m : ℝ)
    (1 - s) * β * (2 * s * b - (1 - s) * β) ≤ γ ^ 2 * (γ ^ (-(1 / E)) - 1) := by
  have hm3 : 3 ≤ m := by omega
  have hdmi := lemma2_2_discrete_master_ineq hm3 G' hE_pos hp'_pos hac B hk1 hk_le x hx1 hxr
  have hoc := lemma2_2_over_cancellation hm hk1 hβ_lt hxr hs_le
  dsimp only at hdmi hoc ⊢
  linarith

/-- Pure-real Zone 1 algebraic core for `lemma2_3_tail_bound`. -/
lemma lemma2_3_zone1_algebra {E β b s lam γ : ℝ} (hE : 50 ≤ E)
    (hβ_pos : 0 < β) (hβ_lt_28 : β < 1 / 28) (hb_pos : 0 < b)
    (hs_pos : 0 < s) (hs_lt_16 : s < 1 / 6)
    (hlam_ge1 : 1 ≤ lam) (hlam_lt : lam < 1 + 2 * b + 2 * b ^ 2)
    (hγ_pos : 0 < γ) (hs_eq : s = lam * (β / b))
    (hγ_eq : γ = β * (b + lam * (1 - β)) / b)
    (hclean : (1 - s) * β * (2 * s * b - (1 - s) * β) ≤ γ ^ 2 * (γ ^ (-(1 / E)) - 1)) :
    β ≤ Phi1 E b := by
  have hE_pos : 0 < E := by linarith
  have hceil_id : 1 / (1 + b) ^ 2 ≤ (2 * lam - 1) / (lam + b) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : (2 * lam - 1) * (1 + b) ^ 2 - 1 * (lam + b) ^ 2 =
        (lam - 1) * (1 + 2 * b + 2 * b ^ 2 - lam) := by ring
    have hprod : 0 ≤ (lam - 1) * (1 + 2 * b + 2 * b ^ 2 - lam) :=
      mul_nonneg (by linarith only [hlam_ge1]) (by linarith only [hlam_lt])
    linarith only [hid, hprod]
  have hγ_lt : γ < β * ((lam + b) / b) := by
    rw [hγ_eq]
    have hnum : b + lam * (1 - β) < lam + b := by
      have : 0 < lam * β := mul_pos (by linarith only [hlam_ge1]) hβ_pos
      linarith only [this]
    have h1 : β * (b + lam * (1 - β)) / b = (β / b) * (b + lam * (1 - β)) := by ring
    have h2 : β * ((lam + b) / b) = (β / b) * (lam + b) := by ring
    rw [h1, h2]; exact mul_lt_mul_of_pos_left hnum (by positivity)
  have hlhs_gt : (5 / 6 : ℝ) * β ^ 2 * (2 * lam - 1) < (1 - s) * β * (2 * s * b - (1 - s) * β) := by
    have hfac : (1 - s) * β * (2 * s * b - (1 - s) * β) =
        (1 - s) * β ^ 2 * (2 * lam - 1 + s) := by
      rw [hs_eq]; field_simp [hb_pos.ne']; ring
    rw [hfac]
    have h1s : 5 / 6 < 1 - s := by linarith only [hs_lt_16]
    have h2l : 0 < 2 * lam - 1 := by linarith only [hlam_ge1]
    have hstep1 : (5 / 6 : ℝ) * (2 * lam - 1) < (1 - s) * (2 * lam - 1 + s) := by
      have ha := mul_lt_mul_of_pos_right h1s h2l
      have hb := mul_lt_mul_of_pos_left (by linarith only [hs_pos] : 2 * lam - 1 < 2 * lam - 1 + s)
        (by linarith only [h1s] : 0 < 1 - s)
      linarith only [ha, hb]
    have hmul := mul_lt_mul_of_pos_right hstep1 (sq_pos_of_pos hβ_pos)
    linarith only [hmul]
  have hγ_rpow_pos : 0 < γ ^ (-(1 / E)) - 1 := by
    have hpos : 0 < (5 / 6 : ℝ) * β ^ 2 * (2 * lam - 1) := by
      have : 0 < 2 * lam - 1 := by linarith only [hlam_ge1]
      positivity
    have hgt0 : 0 < γ ^ 2 * (γ ^ (-(1 / E)) - 1) := lt_of_lt_of_le (lt_trans hpos hlhs_gt) hclean
    exact pos_of_mul_pos_right hgt0 (sq_nonneg γ)
  have hrhs_lt : γ ^ 2 * (γ ^ (-(1 / E)) - 1) <
      β ^ 2 * ((lam + b) / b) ^ 2 * (γ ^ (-(1 / E)) - 1) := by
    have hsq : γ ^ 2 < β ^ 2 * ((lam + b) / b) ^ 2 := by
      have hpow := pow_lt_pow_left₀ hγ_lt hγ_pos.le (by norm_num : 2 ≠ 0)
      rw [mul_pow] at hpow; exact hpow
    exact mul_lt_mul_of_pos_right hsq hγ_rpow_pos
  have hcancel : (5 / 6 : ℝ) * (2 * lam - 1) < ((lam + b) / b) ^ 2 * (γ ^ (-(1 / E)) - 1) := by
    have hcomb : β ^ 2 * ((5 / 6 : ℝ) * (2 * lam - 1)) <
        β ^ 2 * (((lam + b) / b) ^ 2 * (γ ^ (-(1 / E)) - 1)) := by
      linarith only [hlhs_gt, hclean, hrhs_lt]
    exact lt_of_mul_lt_mul_left hcomb (sq_nonneg β)
  have hinv_γ : 1 + (5 / 6 : ℝ) * (b / (1 + b)) ^ 2 ≤ γ ^ (-(1 / E)) := by
    have h1 : (5 / 6 : ℝ) * ((2 * lam - 1) / (lam + b) ^ 2) * b ^ 2 < γ ^ (-(1 / E)) - 1 := by
      have hdiv := div_lt_div_of_pos_right hcancel (by positivity : 0 < ((lam + b) / b) ^ 2)
      rw [mul_div_cancel_left₀ _ (by positivity)] at hdiv
      have hlhs : (5 / 6 : ℝ) * (2 * lam - 1) / ((lam + b) / b) ^ 2 =
          (5 / 6 : ℝ) * ((2 * lam - 1) / (lam + b) ^ 2) * b ^ 2 := by
        field_simp [hb_pos.ne', (by linarith only [hlam_ge1, hb_pos] : lam + b ≠ 0)]
      linarith only [hdiv, hlhs]
    have h2 : (5 / 6 : ℝ) * (b / (1 + b)) ^ 2 ≤
        (5 / 6 : ℝ) * ((2 * lam - 1) / (lam + b) ^ 2) * b ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hceil_id (sq_nonneg b)
      have hl : (1 / (1 + b) ^ 2) * b ^ 2 = (b / (1 + b)) ^ 2 := by rw [div_pow]; ring
      linarith only [hmul, hl]
    linarith only [h1, h2]
  have hγ_ub : γ ≤ (1 + (5 / 6 : ℝ) * (b / (1 + b)) ^ 2) ^ (-E) := by
    have hneg := Real.rpow_le_rpow_of_nonpos (by positivity) hinv_γ (by linarith only [hE_pos] : -E ≤ 0)
    rw [← Real.rpow_mul hγ_pos.le, show -(1 / E) * (-E) = 1 by field_simp [hE_pos.ne'],
        Real.rpow_one] at hneg
    exact hneg
  have hden_ge : (27 / 28 : ℝ) * (1 + b) ≤ b + lam * (1 - β) := by
    have h1β : (27 / 28 : ℝ) < 1 - β := by linarith only [hβ_lt_28]
    have hmul := mul_le_mul_of_nonneg_right hlam_ge1 (by linarith only [h1β] : 0 ≤ 1 - β)
    linarith only [h1β, hmul, hb_pos]
  have hβ_γ : β ≤ (28 / 27 : ℝ) * (b / (1 + b)) * γ := by
    rw [hγ_eq]
    have hrhs : (28 / 27 : ℝ) * (b / (1 + b)) * (β * (b + lam * (1 - β)) / b) =
        β * ((b + lam * (1 - β)) / ((27 / 28 : ℝ) * (1 + b))) := by
      field_simp [hb_pos.ne', (by linarith only [hb_pos] : 1 + b ≠ 0)]
    rw [hrhs]
    have hge1 : 1 ≤ (b + lam * (1 - β)) / ((27 / 28 : ℝ) * (1 + b)) :=
      (one_le_div (by positivity)).mpr hden_ge
    have hmul := mul_le_mul_of_nonneg_left hge1 hβ_pos.le
    linarith only [hmul]
  have h1 : (28 / 27 : ℝ) * (b / (1 + b)) * γ ≤ Phi1 E b := by
    unfold Phi1
    exact mul_le_mul_of_nonneg_left hγ_ub (by positivity)
  linarith only [hβ_γ, h1]

/-- Pure-real Zone 2 algebraic core for `lemma2_3_tail_bound`. -/
lemma lemma2_3_zone2_algebra {E β b s : ℝ} (hE : 50 ≤ E)
    (hβ_pos : 0 < β) (hβ_lt_100 : β < 1 / 100) (hb1 : 1 < b)
    (hs_eq : s = β / (1 - β))
    (hclean : (1 - s) * β * (2 * s * b - (1 - s) * β) ≤ (2 * β) ^ 2 * ((2 * β) ^ (-(1 / E)) - 1)) :
    β ≤ Phi2 E b := by
  have hE_pos : 0 < E := by linarith
  have h1s_eq : 1 - s = (1 - 2 * β) / (1 - β) := by
    rw [hs_eq]; field_simp [(by linarith only [hβ_lt_100] : 1 - β ≠ 0)]; ring
  have hlhs_simp : (1 - s) * β * (2 * s * b - (1 - s) * β) =
      β ^ 2 * ((1 - 2 * β) / (1 - β) ^ 2) * (2 * b - 1 + 2 * β) := by
    rw [h1s_eq, hs_eq]; field_simp [(by linarith only [hβ_lt_100] : 1 - β ≠ 0)]; ring
  have hfac_ge : (49 / 50 : ℝ) ≤ (1 - 2 * β) / (1 - β) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (by linarith only [hβ_lt_100]))]
    have hid : (1 - 2 * β) - (49 / 50 : ℝ) * (1 - β) ^ 2 = (1 / 50 : ℝ) * (1 - 2 * β - 49 * β ^ 2) := by ring
    have hsq : β ^ 2 < 1 / 10000 := by
      have := pow_lt_pow_left₀ hβ_lt_100 hβ_pos.le (by norm_num : 2 ≠ 0)
      linarith
    linarith only [hid, hβ_lt_100, hsq]
  have h2β_inv : (49 * b + 75) / 100 ≤ (2 * β) ^ (-(1 / E)) := by
    rw [hlhs_simp] at hclean
    have hcancel : ((1 - 2 * β) / (1 - β) ^ 2) * (2 * b - 1 + 2 * β) ≤
        4 * ((2 * β) ^ (-(1 / E)) - 1) := by
      have h1 : β ^ 2 * (((1 - 2 * β) / (1 - β) ^ 2) * (2 * b - 1 + 2 * β)) ≤
          β ^ 2 * (4 * ((2 * β) ^ (-(1 / E)) - 1)) := by linarith only [hclean]
      exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hβ_pos)
    have hstep : (49 / 50 : ℝ) * (2 * b - 1) ≤ ((1 - 2 * β) / (1 - β) ^ 2) * (2 * b - 1 + 2 * β) := by
      have h1 : (49 / 50 : ℝ) * (2 * b - 1) ≤ ((1 - 2 * β) / (1 - β) ^ 2) * (2 * b - 1) :=
        mul_le_mul_of_nonneg_right hfac_ge (by linarith only [hb1])
      have h2 : 0 ≤ ((1 - 2 * β) / (1 - β) ^ 2) * (2 * β) := by
        have : 0 < 1 - 2 * β := by linarith only [hβ_lt_100]
        positivity
      linarith only [h1, h2]
    linarith only [hcancel, hstep]
  have hneg := Real.rpow_le_rpow_of_nonpos (by positivity) h2β_inv (by linarith only [hE_pos] : -E ≤ 0)
  rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * β),
      show -(1 / E) * (-E) = 1 by field_simp [hE_pos.ne'], Real.rpow_one] at hneg
  have hrhs : ((49 * b + 75) / 100) ^ (-E) = (100 / (49 * b + 75)) ^ E := by
    rw [show (49 * b + 75) / 100 = (100 / (49 * b + 75))⁻¹ by field_simp,
        Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  rw [hrhs] at hneg
  unfold Phi2; linarith only [hneg]

/-- **Lemma 2.3 (Zero-Residual Two-Zone Ceiling Rounding for All `k ≥ 1`, `m ≥ 40`, `E ≥ 50`).** -/
theorem lemma2_3_tail_bound {m : ℕ} (hm : 40 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {E : ℝ} (hE : 50 ≤ E)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ E)
    {t : ℝ} (ht : 2 / Real.sqrt E ≤ t) :
    (t ≤ 1 → degTail G' t ≤ Phi1 E t) ∧
    (1 < t → degTail G' t ≤ Phi2 E t) := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hm_r : (40 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hE_pos : 0 < E := by linarith
  have hE1 : 1 ≤ E := by linarith
  set B : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => t < degZ G' v)
  by_cases hB_empty : B = ∅
  · have htail0 : degTail G' t = 0 := by unfold degTail; change (B.card : ℝ) / (m : ℝ) = 0; simp [hB_empty]
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
    rw [htail0]
    exact ⟨fun _ => by unfold Phi1; positivity, fun _ => by unfold Phi2; positivity⟩
  · have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB_empty
    set k : ℕ := B.card
    have hk1 : 1 ≤ k := hB_ne.card_pos
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    set β : ℝ := (k : ℝ) / (m : ℝ)
    have hβ_eq : degTail G' t = β := rfl
    have hβ_pos : 0 < β := div_pos hk_pos hm_pos
    set b : ℝ := (∑ v ∈ B, degZ G' v) / (k : ℝ)
    have hb_gt_t : t < b := by
      dsimp [b]; rw [lt_div_iff₀ hk_pos]
      have hsum : ∑ _v ∈ B, t < ∑ v ∈ B, degZ G' v :=
        Finset.sum_lt_sum_of_nonempty hB_ne (fun v hv => (Finset.mem_filter.mp hv).2)
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      dsimp [k]; linarith
    have hb0_pos : 0 < 2 / Real.sqrt E := by positivity
    have hb_gt_b0 : 2 / Real.sqrt E < b := lt_of_le_of_lt ht hb_gt_t
    have hb_pos : 0 < b := lt_trans hb0_pos hb_gt_b0
    -- From Lemma 2.1(2): β b < 1 / (2 E)
    have hβb_le : β * b ≤ (1 - β) / (2 * E) := by
      have h1 := lemma2_1_subset_sum_le hm2 G' hE1 hp'_pos hac B
      have hlhs : β * b = (∑ v ∈ B, degZ G' v) / (m : ℝ) := by
        dsimp [β, b, k]; field_simp [hm_pos.ne', hk_pos.ne']
      linarith
    have hβb_lt : β * b < 1 / (2 * E) := by
      have : (1 - β) / (2 * E) < 1 / (2 * E) := div_lt_div_of_pos_right (by linarith) (by positivity)
      linarith
    have hβ_lt_4sqE : β < 1 / (4 * Real.sqrt E) := by
      have h1 : β * (2 / Real.sqrt E) < 1 / (2 * E) := by
        have := mul_lt_mul_of_pos_left hb_gt_b0 hβ_pos; linarith
      rw [lt_div_iff₀ (by positivity)]
      have hsq : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE_pos.le
      have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * E)).mp h1
      have h3 : β * (2 / Real.sqrt E) * (2 * E) = β * (4 * Real.sqrt E) := by
        field_simp [(Real.sqrt_pos.mpr hE_pos).ne']; nlinarith
      linarith
    have hβ_lt_28 : β < 1 / 28 := by
      have hsqE : (7.07 : ℝ) < Real.sqrt E := by rw [Real.lt_sqrt (by norm_num)]; linarith
      have h1 : 1 / (4 * Real.sqrt E) < 1 / 28 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hk_le_m2 : k ≤ m - 2 := by
      have hk_lt : (k : ℝ) < (m : ℝ) / 28 := by
        have := (div_lt_iff₀ hm_pos).mp hβ_lt_28; linarith
      have hk_lt_m2 : (k : ℝ) < (m : ℝ) - 2 := by linarith
      have : k < m - 2 := by
        have h1 : k + 2 < m := by
          have : (k : ℝ) + 2 < (m : ℝ) := by linarith
          exact_mod_cast this
        omega
      omega
    set r : ℕ := m - k
    have hr_eq : (r : ℝ) = (m : ℝ) - (k : ℝ) := by dsimp [r]; exact Nat.cast_sub (by omega)
    have hr_gt_38 : (38.5 : ℝ) < (r : ℝ) := by
      have hk_lt : (k : ℝ) < (m : ℝ) / 28 := by
        have := (div_lt_iff₀ hm_pos).mp hβ_lt_28; linarith
      linarith
    have hr_ge_39 : 39 ≤ r := by
      have : (38 : ℝ) < (r : ℝ) := by linarith
      have : 38 < r := by exact_mod_cast this
      omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    -- Split by Zone 1 (b ≤ 1) vs Zone 2 (b > 1)
    by_cases hb1 : b ≤ 1
    · -- ZONE 1: b ∈ (b_0, 1]
      have ht_le1 : t < 1 := lt_of_lt_of_le hb_gt_t hb1
      refine ⟨fun _ => ?_, fun ht1 => absurd ht1 (not_lt.mpr ht_le1.le)⟩
      set y : ℝ := β / b * (r : ℝ)
      have hy_pos : 0 < y := by dsimp [y]; positivity
      set x : ℕ := Nat.ceil y
      have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have : y ≤ 0 := Nat.ceil_eq_zero.mp h0; linarith)
      have hy_le_x : y ≤ (x : ℝ) := Nat.le_ceil y
      have hx_lt_y1 : (x : ℝ) < y + 1 := Nat.ceil_lt_add_one hy_pos.le
      set s : ℝ := (x : ℝ) / (r : ℝ)
      have hβ_div_b : β / b < 1 / 8 := by
        have hb2 : 4 / E < b ^ 2 := by
          have hsq : (2 / Real.sqrt E) ^ 2 = 4 / E := by rw [div_pow, Real.sq_sqrt hE_pos.le]; norm_num
          nlinarith
        have h1 : β / b = (β * b) / b ^ 2 := by field_simp [hb_pos.ne']
        rw [h1, div_lt_iff₀ (sq_pos_of_pos hb_pos)]
        have h2 : (1 / 8 : ℝ) * (4 / E) = 1 / (2 * E) := by ring
        nlinarith
      have hs_lt_16 : s < 1 / 6 := by
        have h1 : s < β / b + 1 / (r : ℝ) := by
          dsimp [s, y] at hx_lt_y1 ⊢
          rw [div_lt_iff₀ hr_pos]
          have heq : (β / b + 1 / (r : ℝ)) * (r : ℝ) = β / b * (r : ℝ) + 1 := by
            field_simp [hr_pos.ne']
          linarith
        have h2 : 1 / (r : ℝ) ≤ 1 / 39 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr_ge_39)
        linarith
      have hs_le_30 : s ≤ 0.30 := by linarith
      have hxr : x ≤ m - k - 1 := by
        have hx_lt_r : (x : ℝ) < (r : ℝ) - 1 := by
          have hs_x : (x : ℝ) < (1 / 6 : ℝ) * (r : ℝ) := (div_lt_iff₀ hr_pos).mp hs_lt_16
          linarith
        have : x + 1 < r := by
          have : (x : ℝ) + 1 < (r : ℝ) := by linarith
          exact_mod_cast this
        omega
      -- Invoke combined Lemma 2.2 (DMI + OC)
      have hclean := lemma2_2_clean_dmi hm G' hE_pos hp'_pos hac B hk1 hk_le_m2 hβ_lt_28 x hx1 hxr hs_le_30
      set γ : ℝ := ((k : ℝ) + (x : ℝ)) / (m : ℝ)
      change (1 - s) * β * (2 * s * b - (1 - s) * β) ≤ γ ^ 2 * (γ ^ (-(1 / E)) - 1) at hclean
      -- Ceiling ratio λ := x / y ≥ 1
      set lam : ℝ := (x : ℝ) / y
      have hlam_ge1 : 1 ≤ lam := (one_le_div hy_pos).mpr hy_le_x
      have hs_eq : s = lam * (β / b) := by
        dsimp [s, lam, y]; field_simp [hr_pos.ne', hβ_pos.ne', hb_pos.ne']
      have hy_eq : y = (k : ℝ) * (1 - β) / b := by
        dsimp [y, β]; rw [hr_eq]; field_simp [hm_pos.ne', hb_pos.ne']
      have hlam_lt : lam < 1 + 2 * b + 2 * b ^ 2 := by
        have h1 : lam < 1 + 1 / y := by
          dsimp [lam]; rw [div_lt_iff₀ hy_pos]
          have : (1 + 1 / y) * y = y + 1 := by field_simp [hy_pos.ne']
          linarith only [hx_lt_y1, this]
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have h1β : (27 / 28 : ℝ) < 1 - β := by linarith only [hβ_lt_28]
        have hden_pos : 0 < (k : ℝ) * (1 - β) := mul_pos hk_pos (by linarith only [h1β])
        have h1y : 1 / y < (28 / 27 : ℝ) * b := by
          rw [hy_eq, one_div_div, div_lt_iff₀ hden_pos]
          have h1k : (27 / 28 : ℝ) < (k : ℝ) * (1 - β) := by
            have := mul_le_mul_of_nonneg_right hk_ge1 (by linarith only [h1β] : 0 ≤ 1 - β)
            linarith only [h1β, this]
          have hmul := mul_lt_mul_of_pos_left h1k (by positivity : 0 < (28 / 27 : ℝ) * b)
          have hsimp : (28 / 27 : ℝ) * b * (27 / 28 : ℝ) = b := by ring
          linarith only [hmul, hsimp]
        have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb_pos
        linarith only [h1, h1y, hb_pos, hb2_pos]
      have hγ_eq : γ = β * (b + lam * (1 - β)) / b := by
        have hx_eq : (x : ℝ) = lam * y := by dsimp [lam]; field_simp [hy_pos.ne']
        dsimp [γ]; rw [hx_eq, hy_eq]; dsimp [β]; field_simp [hm_pos.ne', hb_pos.ne']
      have hγ_pos : 0 < γ := by dsimp [γ]; positivity
      have hs_pos : 0 < s := by dsimp [s]; positivity
      have hβ_le_Phi1_b : β ≤ Phi1 E b :=
        lemma2_3_zone1_algebra hE hβ_pos hβ_lt_28 hb_pos hs_pos hs_lt_16 hlam_ge1 hlam_lt
          hγ_pos hs_eq hγ_eq hclean
      have hanti := Phi1_antitone hE ht (le_trans ht hb_gt_t.le) hb_gt_t.le
      rw [hβ_eq]; exact le_trans hβ_le_Phi1_b hanti
    · -- ZONE 2: b > 1, exact integer x = k (zero rounding error!)
      push Not at hb1
      have hβ_lt_100 : β < 1 / 100 := by
        have h1 : β < 1 / (2 * E) := by nlinarith
        have h2 : 1 / (2 * E) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hk_lt_r : k ≤ m - k - 1 := by
        have h2k : (2 * k : ℝ) < (m : ℝ) - 1 := by
          have hk_lt : (k : ℝ) < (m : ℝ) / 100 := by
            have := (div_lt_iff₀ hm_pos).mp hβ_lt_100; linarith
          linarith
        have : 2 * k + 1 < m := by
          have : (2 * k : ℝ) + 1 < (m : ℝ) := by linarith
          exact_mod_cast this
        omega
      set s : ℝ := (k : ℝ) / (r : ℝ)
      have hs_eq : s = β / (1 - β) := by
        dsimp [s, β]; rw [hr_eq]; field_simp [hm_pos.ne', (show (m : ℝ) - (k : ℝ) ≠ 0 by linarith)]
      have hs_lt_02 : s < 0.02 := by
        rw [hs_eq, div_lt_iff₀ (by linarith)]; linarith
      have hclean_raw := lemma2_2_clean_dmi hm G' hE_pos hp'_pos hac B hk1 hk_le_m2 hβ_lt_28 k hk1 hk_lt_r (by linarith)
      have hγ_eq : ((k : ℝ) + (k : ℝ)) / (m : ℝ) = 2 * β := by dsimp [β]; ring
      have hclean : (1 - s) * β * (2 * s * b - (1 - s) * β) ≤ (2 * β) ^ 2 * ((2 * β) ^ (-(1 / E)) - 1) := by
        change (1 - s) * β * (2 * s * b - (1 - s) * β) ≤
          (((k : ℝ) + (k : ℝ)) / (m : ℝ)) ^ 2 * ((((k : ℝ) + (k : ℝ)) / (m : ℝ)) ^ (-(1 / E)) - 1) at hclean_raw
        rwa [hγ_eq] at hclean_raw
      have hβ_le_Phi2_b : β ≤ Phi2 E b :=
        lemma2_3_zone2_algebra hE hβ_pos hβ_lt_100 hb1 hs_eq hclean
      constructor
      · intro ht1
        have h1 : Phi2 E b ≤ Phi2 E 1 :=
          Phi2_antitone hE_pos.le (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr (le_trans (by norm_num) hb1.le)) hb1.le
        have h2 : Phi2 E 1 ≤ Phi1 E 1 := Phi2_one_le_Phi1_one hE_pos.le
        have h3 : Phi1 E 1 ≤ Phi1 E t := Phi1_antitone hE ht (le_trans ht ht1) ht1
        rw [hβ_eq]
        exact le_trans hβ_le_Phi2_b (le_trans h1 (le_trans h2 h3))
      · intro ht1
        have h1 : Phi2 E b ≤ Phi2 E t :=
          Phi2_antitone hE_pos.le (Set.mem_Ici.mpr (le_trans (by norm_num) ht1.le))
            (Set.mem_Ici.mpr (le_trans (by norm_num) hb1.le)) hb_gt_t.le
        rw [hβ_eq]
        exact le_trans hβ_le_Phi2_b h1

end Lemma2_3_Tail

/-! ## Section 5: Proposition 2.4 (`Theorem 2(1)`) — Closed-Form Quadrature `C_var_cf(E)` -/

section Prop2_4_Quadrature

/-- Closed-form Gate 1 Master Variance constant `C_var^{cf}(E)` (`PROOFS_M1_SPEC_UNIFIED.md` (2.3)). -/
noncomputable def C_var_cf (E : ℝ) : ℝ :=
  let u0 := u0_var E
  let a0 : ℝ := 90 / 113
  let a := a0 * E
  1 + 1 / (4 * Real.sqrt E) +
    (56 / 27 : ℝ) * E ^ ((3 : ℝ) / 2) *
      (u0 / (2 * a) + 1 / (4 * a ^ 2 * u0) + (57 / 8 : ℝ) * ((1 + a * u0 ^ 2) / (2 * a ^ 2))) *
      Real.exp (-a * u0 ^ 2) +
    (224 / 45 : ℝ) * (E ^ ((3 : ℝ) / 2) / (E - 1)) * (54 / 59 : ℝ) ^ (E - 1) +
    (10000 / 2401 : ℝ) * (E ^ ((3 : ℝ) / 2) / (E - 2)) * (25 / 31 : ℝ) ^ (E - 2)

/-- Elementary rational log lower bound: `x / (1 + x / 2) ≤ log (1 + x)` for all `x ≥ 0`. -/
lemma div_one_add_half_le_log {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x / 2) ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - t / (1 + t / 2)
  have hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt f (t ^ 2 / (4 * (1 + t) * (1 + t / 2) ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log (by linarith)
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun s : ℝ => s / (1 + s / 2)) (1 / (1 + t / 2) ^ 2) t := by
      have hd : HasDerivAt (fun s : ℝ => 1 + s / 2) (1 / 2) t := by
        have := (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).div_const 2)
        refine this.congr_deriv ?_; ring
      have hq := (hasDerivAt_id' t).fun_div hd (by linarith)
      refine hq.congr_deriv ?_; ring
    refine (h1.fun_sub h2).congr_deriv ?_
    field_simp [(by linarith : 1 + t ≠ 0), (by linarith : 1 + t / 2 ≠ 0)]; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      exact (hderiv t ht0).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(hderiv t ht0).deriv]; positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [f] at hf0 hfx; linarith

/-- Elementary cubic convexity bound `(1 - u)^{-3} ≤ 1 + (57/8) u` on `[0, 1/3]`. -/
lemma inv_cube_le_linear {u : ℝ} (hu0 : 0 ≤ u) (hu13 : u ≤ 1 / 3) :
    1 / (1 - u) ^ 3 ≤ 1 + (57 / 8 : ℝ) * u := by
  have h1u : 0 < 1 - u := by linarith
  rw [div_le_iff₀ (pow_pos h1u 3)]
  have hid : (1 + (57 / 8 : ℝ) * u) * (1 - u) ^ 3 - 1 =
      (u / 8) * (1 - 3 * u) * (33 - 48 * u + 19 * u ^ 2) := by ring
  have hq : 0 ≤ 33 - 48 * u + 19 * u ^ 2 := by
    have : 33 - 48 * u + 19 * u ^ 2 = 19 * (u - 24 / 19) ^ 2 + 51 / 19 := by ring
    nlinarith [sq_nonneg (u - 24 / 19)]
  have hnonneg : 0 ≤ (u / 8) * (1 - 3 * u) * (33 - 48 * u + 19 * u ^ 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hq
  linarith

/-- Quadrature Piece 1 (Main `I_1` on `[2/√E, 1/2]`): exact elementary `HasDerivAt` upper bound. -/
lemma integral_Phi1_main {E : ℝ} (hE : 50 ≤ E) :
    let b₀ : ℝ := 2 / Real.sqrt E
    let u0 : ℝ := u0_var E
    let a : ℝ := (90 / 113 : ℝ) * E
    (∫ t in b₀..(1 / 2 : ℝ), 2 * t * Phi1 E t) ≤
      (56 / 27 : ℝ) *
        (u0 / (2 * a) + 1 / (4 * a ^ 2 * u0) + (57 / 8 : ℝ) * ((1 + a * u0 ^ 2) / (2 * a ^ 2))) *
        Real.exp (-a * u0 ^ 2) := by
  intro b₀ u0 a
  have hE_pos : 0 < E := by linarith
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hsqE : (7 : ℝ) < Real.sqrt E := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hb₀_pos : 0 < b₀ := by dsimp [b₀]; positivity
  have hb₀_lt_half : b₀ < 1 / 2 := by
    dsimp [b₀]; rw [div_lt_iff₀ (Real.sqrt_pos.mpr hE_pos)]; linarith
  let u : ℝ → ℝ := fun t => t / (1 + t)
  let G : ℝ → ℝ := fun t =>
    -(56 / 27 : ℝ) *
      (u t / (2 * a) + 1 / (4 * a ^ 2 * u t) + (57 / 8 : ℝ) * ((1 + a * (u t) ^ 2) / (2 * a ^ 2))) *
      Real.exp (-a * (u t) ^ 2)
  let g : ℝ → ℝ := fun t =>
    (56 / 27 : ℝ) * ((u t) ^ 2 + 1 / (4 * a ^ 2 * (u t) ^ 2) + (57 / 8 : ℝ) * (u t) ^ 3) *
      Real.exp (-a * (u t) ^ 2) / (1 + t) ^ 2
  -- Verify G'(t) = g(t) for all t > 0
  have hderiv : ∀ t ∈ Set.uIcc b₀ (1 / 2 : ℝ), HasDerivAt G (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le hb₀_lt_half.le] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hb₀_pos ht.1
    have h1t : 0 < 1 + t := by linarith
    have hu_pos : 0 < u t := div_pos ht_pos h1t
    have du : HasDerivAt u (1 / (1 + t) ^ 2) t := by
      have hq := (hasDerivAt_id' t).fun_div ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)) h1t.ne'
      refine hq.congr_deriv ?_; ring
    -- Differentiate outer function H(v) = -(56/27) * (v/(2a) + 1/(4a^2 v) + (57/8)(1 + a v^2)/(2a^2)) * exp(-a v^2)
    let H : ℝ → ℝ := fun v =>
      -(56 / 27 : ℝ) *
        (v / (2 * a) + 1 / (4 * a ^ 2 * v) + (57 / 8 : ℝ) * ((1 + a * v ^ 2) / (2 * a ^ 2))) *
        Real.exp (-a * v ^ 2)
    have dH : HasDerivAt H
        ((56 / 27 : ℝ) * ((u t) ^ 2 + 1 / (4 * a ^ 2 * (u t) ^ 2) + (57 / 8 : ℝ) * (u t) ^ 3) *
          Real.exp (-a * (u t) ^ 2)) (u t) := by
      set v : ℝ := u t
      have hv_pos : 0 < v := hu_pos
      have d1 : HasDerivAt (fun s : ℝ => s / (2 * a)) (1 / (2 * a)) v := by
        simpa using (hasDerivAt_id v).div_const (2 * a)
      have d2 : HasDerivAt (fun s : ℝ => 1 / (4 * a ^ 2 * s)) (-(1 / (4 * a ^ 2 * v ^ 2))) v := by
        have hden : HasDerivAt (fun s : ℝ => 4 * a ^ 2 * s) (4 * a ^ 2) v := by
          simpa using (hasDerivAt_id v).const_mul (4 * a ^ 2)
        have hq := (hasDerivAt_const v (1 : ℝ)).fun_div hden (by positivity)
        refine hq.congr_deriv ?_; field_simp [ha_pos.ne', hv_pos.ne']; ring
      have d3 : HasDerivAt (fun s : ℝ => (57 / 8 : ℝ) * ((1 + a * s ^ 2) / (2 * a ^ 2)))
          ((57 / 8 : ℝ) * (v / a)) v := by
        have hnum : HasDerivAt (fun s : ℝ => 1 + a * s ^ 2) (2 * a * v) v := by
          have := (hasDerivAt_const v (1 : ℝ)).fun_add ((hasDerivAt_pow 2 v).const_mul a)
          refine this.congr_deriv ?_; ring
        have hq := (hnum.div_const (2 * a ^ 2)).const_mul (57 / 8 : ℝ)
        refine hq.congr_deriv ?_; field_simp [ha_pos.ne']
      have dpoly := ((d1.fun_add d2).fun_add d3).const_mul (-(56 / 27 : ℝ))
      have dexp : HasDerivAt (fun s : ℝ => Real.exp (-a * s ^ 2))
          ((-2 * a * v) * Real.exp (-a * v ^ 2)) v := by
        have harg : HasDerivAt (fun s : ℝ => -a * s ^ 2) (-2 * a * v) v := by
          have := (hasDerivAt_pow 2 v).const_mul (-a)
          refine this.congr_deriv ?_; ring
        have := harg.exp
        refine this.congr_deriv ?_; ring
      have dprod := dpoly.fun_mul dexp
      refine dprod.congr_deriv ?_
      field_simp [ha_pos.ne', hv_pos.ne']; ring
    have hcomp := dH.comp t du
    refine hcomp.congr_deriv ?_
    dsimp [g]; ring
  -- Pointwise domination: 2 t Phi1 E t ≤ g t on [b₀, 1/2]
  have hdom : ∀ t ∈ Set.Icc b₀ (1 / 2 : ℝ), 2 * t * Phi1 E t ≤ g t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hb₀_pos ht.1
    have h1t : 0 < 1 + t := by linarith
    have hu0 : 0 ≤ u t := div_nonneg ht_pos.le h1t.le
    have hu13 : u t ≤ 1 / 3 := by dsimp [u]; rw [div_le_iff₀ h1t]; linarith [ht.2]
    have h1u_eq : 1 - u t = 1 / (1 + t) := by dsimp [u]; field_simp [h1t.ne']; ring
    have hpow_exp : (1 + (5 / 6 : ℝ) * (u t) ^ 2) ^ (-E) ≤ Real.exp (-a * (u t) ^ 2) := by
      have hx0 : 0 ≤ (5 / 6 : ℝ) * (u t) ^ 2 := by positivity
      have hx_le : (5 / 6 : ℝ) * (u t) ^ 2 ≤ 5 / 54 := by nlinarith
      have hlog_ge : (90 / 113 : ℝ) * (u t) ^ 2 ≤ Real.log (1 + (5 / 6 : ℝ) * (u t) ^ 2) := by
        have h1 := div_one_add_half_le_log hx0
        have h2 : (90 / 113 : ℝ) * (u t) ^ 2 ≤
            ((5 / 6 : ℝ) * (u t) ^ 2) / (1 + ((5 / 6 : ℝ) * (u t) ^ 2) / 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hden : 1 + ((5 / 6 : ℝ) * (u t) ^ 2) / 2 ≤ 113 / 108 := by linarith
          nlinarith [sq_nonneg (u t)]
        linarith
      rw [Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.mpr ?_
      dsimp [a]; nlinarith
    have hcub : (1 + t) ^ 3 ≤ 1 + (57 / 8 : ℝ) * u t := by
      have h := inv_cube_le_linear hu0 hu13
      rw [h1u_eq, one_div_pow, one_div_one_div] at h
      exact h
    have hrew : 2 * t * Phi1 E t =
        (56 / 27 : ℝ) * ((u t) ^ 2 * (1 + t) ^ 3) * (1 + (5 / 6 : ℝ) * (u t) ^ 2) ^ (-E) / (1 + t) ^ 2 := by
      unfold Phi1; dsimp [u]; field_simp [h1t.ne']; ring
    rw [hrew]
    dsimp [g]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : (u t) ^ 2 * (1 + t) ^ 3 ≤ (u t) ^ 2 + 1 / (4 * a ^ 2 * (u t) ^ 2) + (57 / 8 : ℝ) * (u t) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hcub (sq_nonneg (u t))
      have hpos : 0 ≤ 1 / (4 * a ^ 2 * (u t) ^ 2) := by positivity
      linarith
    have h2 : (56 / 27 : ℝ) * ((u t) ^ 2 * (1 + t) ^ 3) * (1 + (5 / 6 : ℝ) * (u t) ^ 2) ^ (-E) ≤
        (56 / 27 : ℝ) * ((u t) ^ 2 + 1 / (4 * a ^ 2 * (u t) ^ 2) + (57 / 8 : ℝ) * (u t) ^ 3) *
        Real.exp (-a * (u t) ^ 2) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hpow_exp
        (Real.rpow_nonneg (by positivity) _) (by positivity)
    exact h2
  -- Continuity & integrability on [b₀, 1/2]
  have hcont_l : ContinuousOn (fun t : ℝ => 2 * t * Phi1 E t) (Set.uIcc b₀ (1 / 2 : ℝ)) := by
    rw [Set.uIcc_of_le hb₀_lt_half.le]
    unfold Phi1
    refine (continuousOn_const.mul continuousOn_id).mul ?_
    have hdiv : ContinuousOn (fun t : ℝ => t / (1 + t)) (Set.Icc b₀ (1 / 2 : ℝ)) :=
      continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun t ht => by linarith [ht.1])
    refine (continuousOn_const.mul hdiv).mul ?_
    refine ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_const.mul (hdiv.pow 2))) ?_
    intro t _; left; exact (by positivity : (0 : ℝ) < 1 + (5 / 6 : ℝ) * (t / (1 + t)) ^ 2).ne'
  have hcont_r : ContinuousOn g (Set.uIcc b₀ (1 / 2 : ℝ)) := by
    rw [Set.uIcc_of_le hb₀_lt_half.le]
    dsimp [g, u]
    have hdiv : ContinuousOn (fun t : ℝ => t / (1 + t)) (Set.Icc b₀ (1 / 2 : ℝ)) :=
      continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun t ht => by linarith [ht.1])
    have hu_ne : ∀ t ∈ Set.Icc b₀ (1 / 2 : ℝ), t / (1 + t) ≠ 0 :=
      fun t ht => (div_pos (lt_of_lt_of_le hb₀_pos ht.1) (by linarith [ht.1])).ne'
    refine ((continuousOn_const.mul
      (((hdiv.pow 2).add (continuousOn_const.div (continuousOn_const.mul (hdiv.pow 2))
        (fun t ht => mul_ne_zero (by positivity) (pow_ne_zero 2 (hu_ne t ht))))).add
        (continuousOn_const.mul (hdiv.pow 3)))).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hdiv.pow 2)))).div
      ((continuousOn_const.add continuousOn_id).pow 2)
      (fun t ht => pow_ne_zero 2 (by show 1 + t ≠ 0; linarith [ht.1]))
  have hmono_int := intervalIntegral.integral_mono_on hb₀_lt_half.le
    (hcont_l.intervalIntegrable (μ := MeasureTheory.volume))
    (hcont_r.intervalIntegrable (μ := MeasureTheory.volume)) hdom
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_r.intervalIntegrable (μ := MeasureTheory.volume))
  have hG_half : G (1 / 2 : ℝ) ≤ 0 := by
    dsimp [G, u]
    have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) / (1 + 1 / 2) := by norm_num
    have hpos2 : 0 < Real.exp (-a * ((1 / 2 : ℝ) / (1 + 1 / 2)) ^ 2) := Real.exp_pos _
    have hbrack : 0 ≤ ((1 / 2 : ℝ) / (1 + 1 / 2)) / (2 * a) +
        1 / (4 * a ^ 2 * ((1 / 2 : ℝ) / (1 + 1 / 2))) +
        (57 / 8 : ℝ) * ((1 + a * ((1 / 2 : ℝ) / (1 + 1 / 2)) ^ 2) / (2 * a ^ 2)) := by positivity
    nlinarith
  have hu_b0 : u b₀ = u0 := by
    dsimp [u, b₀, u0, u0_var]; field_simp [(Real.sqrt_pos.mpr hE_pos).ne']
  have hG_b0 : -G b₀ = (56 / 27 : ℝ) *
      (u0 / (2 * a) + 1 / (4 * a ^ 2 * u0) + (57 / 8 : ℝ) * ((1 + a * u0 ^ 2) / (2 * a ^ 2))) *
      Real.exp (-a * u0 ^ 2) := by
    dsimp [G]; rw [hu_b0]; ring
  linarith

/-- Quadrature Piece 2 (Tail `I_1` on `[1/2, 1]`): exact elementary `HasDerivAt` upper bound. -/
lemma integral_Phi1_tail {E : ℝ} (hE : 50 ≤ E) :
    (∫ t in (1 / 2 : ℝ)..1, 2 * t * Phi1 E t) ≤
      (224 / 45 : ℝ) / (E - 1) * (54 / 59 : ℝ) ^ (E - 1) := by
  have hE1 : 0 < E - 1 := by linarith
  let u : ℝ → ℝ := fun t => t / (1 + t)
  let G : ℝ → ℝ := fun t =>
    -(224 / 45 : ℝ) / (E - 1) * (1 + (5 / 6 : ℝ) * (u t) ^ 2) ^ (1 - E)
  let g : ℝ → ℝ := fun t =>
    (224 / 27 : ℝ) * (u t / (1 + t) ^ 2) * (1 + (5 / 6 : ℝ) * (u t) ^ 2) ^ (-E)
  have hderiv : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt G (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hbase : 0 < 1 + (5 / 6 : ℝ) * (u t) ^ 2 := by positivity
    have du : HasDerivAt u (1 / (1 + t) ^ 2) t := by
      have hq := (hasDerivAt_id' t).fun_div ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)) h1t.ne'
      refine hq.congr_deriv ?_; ring
    have d_inner : HasDerivAt (fun s : ℝ => 1 + (5 / 6 : ℝ) * (u s) ^ 2)
        ((5 / 3 : ℝ) * u t * (1 / (1 + t) ^ 2)) t := by
      have dsq := (du.pow 2).const_mul (5 / 6 : ℝ)
      have dadd := (hasDerivAt_const t (1 : ℝ)).fun_add dsq
      refine dadd.congr_deriv ?_; ring
    have d_rpow := hasDerivAt_rpow_const_of_pos (p := 1 - E) d_inner hbase
    have dG := d_rpow.const_mul (-(224 / 45 : ℝ) / (E - 1))
    refine dG.congr_deriv ?_
    have hexp : 1 - E - 1 = -E := by ring
    rw [hexp]
    dsimp [g]; field_simp [hE1.ne', h1t.ne']; ring
  have hdom : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, 2 * t * Phi1 E t ≤ g t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hrew : 2 * t * Phi1 E t =
        (56 / 27 : ℝ) * (t * (1 + t) ^ 2) * (u t / (1 + t) ^ 2) * (1 + (5 / 6 : ℝ) * (u t) ^ 2) ^ (-E) := by
      unfold Phi1; dsimp [u]; field_simp [h1t.ne']; ring
    rw [hrew]; dsimp [g]
    have h4 : t * (1 + t) ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
    have hpos : 0 ≤ (u t / (1 + t) ^ 2) * (1 + (5 / 6 : ℝ) * (u t) ^ 2) ^ (-E) := by
      dsimp [u]; refine mul_nonneg (div_nonneg (div_nonneg (by linarith [ht.1]) h1t.le) (sq_nonneg _))
        (Real.rpow_nonneg (by positivity) _)
    have hcoef : (56 / 27 : ℝ) * (t * (1 + t) ^ 2) ≤ 224 / 27 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hpos
    linarith
  have hcont_l : ContinuousOn (fun t : ℝ => 2 * t * Phi1 E t) (Set.uIcc (1 / 2 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    unfold Phi1
    have hdiv : ContinuousOn u (Set.Icc (1 / 2 : ℝ) 1) :=
      continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun t ht => by linarith [ht.1])
    refine (continuousOn_const.mul continuousOn_id).mul ((continuousOn_const.mul hdiv).mul ?_)
    exact ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_const.mul (hdiv.pow 2)))
      (fun t _ => Or.inl (by positivity : (0 : ℝ) < 1 + (5 / 6 : ℝ) * (u t) ^ 2).ne')
  have hcont_r : ContinuousOn g (Set.uIcc (1 / 2 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    dsimp [g]
    have hdiv : ContinuousOn u (Set.Icc (1 / 2 : ℝ) 1) :=
      continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun t ht => by linarith [ht.1])
    refine (continuousOn_const.mul (hdiv.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun t ht => pow_ne_zero 2 (by show 1 + t ≠ 0; linarith [ht.1])))).mul ?_
    exact ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_const.mul (hdiv.pow 2)))
      (fun t _ => Or.inl (by positivity : (0 : ℝ) < 1 + (5 / 6 : ℝ) * (u t) ^ 2).ne')
  have hmono_int := intervalIntegral.integral_mono_on (by norm_num)
    (hcont_l.intervalIntegrable (μ := MeasureTheory.volume))
    (hcont_r.intervalIntegrable (μ := MeasureTheory.volume)) hdom
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_r.intervalIntegrable (μ := MeasureTheory.volume))
  have hG1 : G 1 ≤ 0 := by
    dsimp [G]
    refine mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith only [hE]))
      (Real.rpow_nonneg (by positivity) _)
  have hG_half : -G (1 / 2 : ℝ) = (224 / 45 : ℝ) / (E - 1) * (54 / 59 : ℝ) ^ (E - 1) := by
    dsimp [G, u]
    have hbase : 1 + (5 / 6 : ℝ) * ((1 / 2 : ℝ) / (1 + 1 / 2)) ^ 2 = (54 / 59 : ℝ)⁻¹ := by norm_num
    rw [hbase, Real.inv_rpow (by norm_num), show 1 - E = -(E - 1) by ring,
        Real.rpow_neg (by norm_num), inv_inv]
    ring
  linarith

/-- Quadrature Piece 3 (Zone 2 tail `I_2` on `[1, M_hi]`): exact elementary `HasDerivAt` bound. -/
lemma integral_Phi2_tail {E M_hi : ℝ} (hE : 50 ≤ E) (hM : 1 ≤ M_hi) :
    (∫ t in (1 : ℝ)..M_hi, 2 * t * Phi2 E t) ≤
      (10000 / 2401 : ℝ) / (E - 2) * (25 / 31 : ℝ) ^ (E - 2) := by
  have hE2 : 0 < E - 2 := by linarith
  let G : ℝ → ℝ := fun t =>
    -(10000 / 2401 : ℝ) / (E - 2) * (100 / (49 * t + 75)) ^ (E - 2)
  let g : ℝ → ℝ := fun t =>
    (100 / 49 : ℝ) * (100 / (49 * t + 75)) ^ (E - 1)
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) M_hi, HasDerivAt G (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le hM] at ht
    have hden : 0 < 49 * t + 75 := by linarith [ht.1]
    have hbase : 0 < 100 / (49 * t + 75) := by positivity
    have d_inner : HasDerivAt (fun s : ℝ => 100 / (49 * s + 75))
        (-4900 / (49 * t + 75) ^ 2) t := by
      have hd : HasDerivAt (fun s : ℝ => 49 * s + 75) 49 t := by
        have := ((hasDerivAt_id t).const_mul (49 : ℝ)).fun_add (hasDerivAt_const t (75 : ℝ))
        refine this.congr_deriv ?_; ring
      have hq := (hasDerivAt_const t (100 : ℝ)).fun_div hd hden.ne'
      refine hq.congr_deriv ?_; ring
    have d_rpow := hasDerivAt_rpow_const_of_pos (p := E - 2) d_inner hbase
    have dG := d_rpow.const_mul (-(10000 / 2401 : ℝ) / (E - 2))
    refine dG.congr_deriv ?_
    have hsplit : (100 / (49 * t + 75)) ^ (E - 1) =
        (100 / (49 * t + 75)) ^ (E - 2 - 1) * (100 / (49 * t + 75)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hbase]; congr 1; ring
    dsimp [g]; rw [hsplit]
    field_simp [hE2.ne', hden.ne']; ring
  have hdom : ∀ t ∈ Set.Icc (1 : ℝ) M_hi, 2 * t * Phi2 E t ≤ g t := by
    intro t ht
    have hden : 0 < 49 * t + 75 := by linarith [ht.1]
    have hbase : 0 < 100 / (49 * t + 75) := by positivity
    unfold Phi2; dsimp [g]
    have hsplit : (100 / (49 * t + 75)) ^ E =
        (100 / (49 * t + 75)) ^ (E - 1) * (100 / (49 * t + 75)) := by
      rw [← Real.rpow_add_one hbase.ne']; congr 1; ring
    rw [hsplit]
    have h1 : 2 * t * ((1 / 2 : ℝ) * ((100 / (49 * t + 75)) ^ (E - 1) * (100 / (49 * t + 75)))) =
        (100 * t / (49 * t + 75)) * (100 / (49 * t + 75)) ^ (E - 1) := by ring
    rw [h1]
    have hcoef : 100 * t / (49 * t + 75) ≤ 100 / 49 := by
      rw [div_le_div_iff₀ hden (by norm_num)]; linarith [ht.1]
    exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hbase.le _)
  have hcont_l : ContinuousOn (fun t : ℝ => 2 * t * Phi2 E t) (Set.uIcc (1 : ℝ) M_hi) := by
    rw [Set.uIcc_of_le hM]
    unfold Phi2
    refine (continuousOn_const.mul continuousOn_id).mul (continuousOn_const.mul ?_)
    have hdiv : ContinuousOn (fun t : ℝ => 100 / (49 * t + 75)) (Set.Icc (1 : ℝ) M_hi) :=
      continuousOn_const.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
        (fun t ht => by linarith [ht.1])
    exact hdiv.rpow_const (fun t ht => Or.inl (div_ne_zero (by norm_num) (by linarith [ht.1])))
  have hcont_r : ContinuousOn g (Set.uIcc (1 : ℝ) M_hi) := by
    rw [Set.uIcc_of_le hM]
    dsimp [g]
    have hdiv : ContinuousOn (fun t : ℝ => 100 / (49 * t + 75)) (Set.Icc (1 : ℝ) M_hi) :=
      continuousOn_const.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
        (fun t ht => by linarith [ht.1])
    exact continuousOn_const.mul
      (hdiv.rpow_const (fun t ht => Or.inl (div_ne_zero (by norm_num) (by linarith [ht.1]))))
  have hmono_int := intervalIntegral.integral_mono_on hM
    (hcont_l.intervalIntegrable (μ := MeasureTheory.volume))
    (hcont_r.intervalIntegrable (μ := MeasureTheory.volume)) hdom
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_r.intervalIntegrable (μ := MeasureTheory.volume))
  have hGM : G M_hi ≤ 0 := by
    dsimp [G]
    have h1 : 0 ≤ (10000 / 2401 : ℝ) / (E - 2) := by positivity
    have h2 : 0 ≤ (100 / (49 * M_hi + 75)) ^ (E - 2) := Real.rpow_nonneg (by positivity) _
    rw [neg_div, neg_mul]; exact neg_nonpos.mpr (mul_nonneg h1 h2)
  have hG1 : -G 1 = (10000 / 2401 : ℝ) / (E - 2) * (25 / 31 : ℝ) ^ (E - 2) := by
    dsimp [G]
    rw [show (100 : ℝ) / (49 * 1 + 75) = 25 / 31 by norm_num]; ring
  linarith

/-- **Proposition 2.4 (`Theorem 2(1)` — Zero-`O(·)` Finite-`m` Master Degree Variance).**
For EVERY `E ≥ 50` and EVERY finite simple graph `G'` on `m ≥ 40` vertices with `p' > 0`
obeying `(AC)` at `E`: `Var(d / d̄) ≤ C_var_cf(E) / E^{3/2}`. -/
theorem prop2_4_master_degree_variance {m : ℕ} (hm : 40 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {E : ℝ} (hE : 50 ≤ E)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hac : HasAllScaleCap G' Finset.univ E) :
    degVar G' ≤ C_var_cf E / E ^ ((3 : ℝ) / 2) := by
  have hm2 : 2 ≤ m := by omega
  have hE_pos : 0 < E := by linarith
  have hE1 : 1 ≤ E := by linarith
  set b₀ : ℝ := 2 / Real.sqrt E
  have hsqE : (7 : ℝ) < Real.sqrt E := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hb₀_pos : 0 < b₀ := by dsimp [b₀]; positivity
  have hb₀_lt_half : b₀ < 1 / 2 := by
    dsimp [b₀]; rw [div_lt_iff₀ (Real.sqrt_pos.mpr hE_pos)]; linarith
  -- Choose finite cutoff M_hi ≥ 1 strictly above max_v Z_v
  set M_hi : ℝ := max 1 (∑ v : Fin m, |degZ G' v|)
  have hM_ge1 : 1 ≤ M_hi := le_max_left _ _
  have hM_bound : ∀ v : Fin m, degZ G' v ≤ M_hi := by
    intro v
    have h1 : degZ G' v ≤ |degZ G' v| := le_abs_self _
    have h2 : |degZ G' v| ≤ ∑ u : Fin m, |degZ G' u| :=
      Finset.single_le_sum (f := fun u : Fin m => |degZ G' u|) (fun u _ => abs_nonneg _) (Finset.mem_univ v)
    exact le_trans (le_trans h1 h2) (le_max_right _ _)
  rcases lemma2_1_layer_cake hm2 G' hE1 hb₀_pos (by linarith) hp'_pos hac hM_bound with
    ⟨hint_all, hvar_lc⟩
  -- Split ∫_{b₀}^{M_hi} = ∫_{b₀}^{1/2} + ∫_{1/2}^{1} + ∫_{1}^{M_hi}
  have hint_1 : IntervalIntegrable (fun t => 2 * t * degTail G' t) MeasureTheory.volume b₀ (1 / 2) :=
    hint_all.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hb₀_lt_half.le, by linarith⟩))
  have hint_2 : IntervalIntegrable (fun t => 2 * t * degTail G' t) MeasureTheory.volume (1 / 2) 1 :=
    hint_all.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hb₀_lt_half.le, by linarith⟩)
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hM_ge1⟩))
  have hint_3 : IntervalIntegrable (fun t => 2 * t * degTail G' t) MeasureTheory.volume 1 M_hi :=
    hint_all.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hM_ge1⟩)
      (Set.right_mem_uIcc))
  have hsplit : (∫ t in b₀..M_hi, 2 * t * degTail G' t) =
      (∫ t in b₀..(1 / 2 : ℝ), 2 * t * degTail G' t) +
      (∫ t in (1 / 2 : ℝ)..1, 2 * t * degTail G' t) +
      (∫ t in (1 : ℝ)..M_hi, 2 * t * degTail G' t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3,
        ← intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
  -- Pointwise domination on each of the 3 pieces via Lemma 2.3
  have hcont_p1 : ContinuousOn (fun t : ℝ => 2 * t * Phi1 E t) (Set.Icc b₀ 1) := by
    unfold Phi1
    have hdiv : ContinuousOn (fun t : ℝ => t / (1 + t)) (Set.Icc b₀ 1) :=
      continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun t ht => by linarith [ht.1])
    refine (continuousOn_const.mul continuousOn_id).mul ((continuousOn_const.mul hdiv).mul ?_)
    exact ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_const.mul (hdiv.pow 2)))
      (fun t _ => Or.inl (by positivity : (0 : ℝ) < 1 + (5 / 6 : ℝ) * (t / (1 + t)) ^ 2).ne')
  have hcont_p2 : ContinuousOn (fun t : ℝ => 2 * t * Phi2 E t) (Set.Icc 1 M_hi) := by
    unfold Phi2
    refine (continuousOn_const.mul continuousOn_id).mul (continuousOn_const.mul ?_)
    have hdiv : ContinuousOn (fun t : ℝ => 100 / (49 * t + 75)) (Set.Icc 1 M_hi) :=
      continuousOn_const.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
        (fun t ht => by linarith [ht.1])
    exact hdiv.rpow_const (fun t ht => Or.inl (div_ne_zero (by norm_num) (by linarith [ht.1])))
  have hI1a : (∫ t in b₀..(1 / 2 : ℝ), 2 * t * degTail G' t) ≤
      ∫ t in b₀..(1 / 2 : ℝ), 2 * t * Phi1 E t := by
    refine intervalIntegral.integral_mono_on hb₀_lt_half.le hint_1 ?_ ?_
    · exact (hcont_p1.mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable_of_Icc hb₀_lt_half.le
    · intro t ht
      have h23 := (lemma2_3_tail_bound hm G' hE hp'_pos hac ht.1).1 (by linarith [ht.2])
      exact mul_le_mul_of_nonneg_left h23 (by linarith [ht.1])
  have hI1b : (∫ t in (1 / 2 : ℝ)..1, 2 * t * degTail G' t) ≤
      ∫ t in (1 / 2 : ℝ)..1, 2 * t * Phi1 E t := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_2 ?_ ?_
    · exact (hcont_p1.mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable_of_Icc (by norm_num)
    · intro t ht
      have h23 := (lemma2_3_tail_bound hm G' hE hp'_pos hac (by linarith [ht.1])).1 ht.2
      exact mul_le_mul_of_nonneg_left h23 (by linarith [ht.1])
  have hI2 : (∫ t in (1 : ℝ)..M_hi, 2 * t * degTail G' t) ≤
      ∫ t in (1 : ℝ)..M_hi, 2 * t * Phi2 E t := by
    -- Notice at endpoint t = 1, integrands may differ on singleton {1} (measure 0), so use integral_mono_ae!
    have hcont2 := hcont_p2.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hM_ge1
    refine intervalIntegral.integral_mono_ae_restrict hM_ge1 hint_3 hcont2 ?_
    have hae1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [MeasureTheory.ae_restrict_of_ae hae1,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hne hmem
    have ht1 : 1 < t := lt_of_le_of_ne hmem.1 hne.symm
    have h23 := (lemma2_3_tail_bound hm G' hE hp'_pos hac (by linarith)).2 ht1
    exact mul_le_mul_of_nonneg_left h23 (by linarith)
  have hQ1 := integral_Phi1_main hE
  have hQ2 := integral_Phi1_tail hE
  have hQ3 := integral_Phi2_tail hE hM_ge1
  have hE32_pos : 0 < E ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hE_pos _
  have hE32_eq : E ^ ((3 : ℝ) / 2) = E * Real.sqrt E := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hE_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
  have hE2_eq : E ^ 2 = E ^ ((3 : ℝ) / 2) * Real.sqrt E := by
    rw [hE32_eq, mul_assoc, Real.mul_self_sqrt hE_pos.le]; ring
  have hbase_terms : 1 / (4 * E ^ 2) + b₀ / (2 * E) =
      (1 + 1 / (4 * Real.sqrt E)) / E ^ ((3 : ℝ) / 2) := by
    dsimp [b₀]; rw [hE2_eq, hE32_eq]
    field_simp [hE_pos.ne', (Real.sqrt_pos.mpr hE_pos).ne']; ring
  -- Divide C_var_cf E by E^(3/2)
  have hC_div : C_var_cf E / E ^ ((3 : ℝ) / 2) =
      (1 + 1 / (4 * Real.sqrt E)) / E ^ ((3 : ℝ) / 2) +
      (56 / 27 : ℝ) *
        (u0_var E / (2 * ((90 / 113 : ℝ) * E)) + 1 / (4 * ((90 / 113 : ℝ) * E) ^ 2 * u0_var E) +
          (57 / 8 : ℝ) * ((1 + ((90 / 113 : ℝ) * E) * (u0_var E) ^ 2) / (2 * ((90 / 113 : ℝ) * E) ^ 2))) *
        Real.exp (-((90 / 113 : ℝ) * E) * (u0_var E) ^ 2) +
      (224 / 45 : ℝ) / (E - 1) * (54 / 59 : ℝ) ^ (E - 1) +
      (10000 / 2401 : ℝ) / (E - 2) * (25 / 31 : ℝ) ^ (E - 2) := by
    unfold C_var_cf
    field_simp [hE32_pos.ne', (show E - 1 ≠ 0 by linarith), (show E - 2 ≠ 0 by linarith)]
  rw [hC_div, ← hbase_terms]
  dsimp only at hQ1
  linarith [hvar_lc, hsplit, hI1a, hI1b, hI2, hQ1, hQ2, hQ3]

/-- **Strict Monotonicity of `C_var_cf(E)` on `[50, ∞)`** (`Proposition 2.4`). -/
theorem C_var_cf_strictAnti : StrictAntiOn C_var_cf (Set.Ici (50 : ℝ)) := by
  -- Express C_var_cf E as sum of 5 terms in E, each antitone (and first strictly antitone) on [50, ∞)
  let w : ℝ → ℝ := fun E => 2 * Real.sqrt E / (Real.sqrt E + 2)
  have hw_mono : StrictMonoOn w (Set.Ici (50 : ℝ)) := by
    intro E₁ hE₁ E₂ hE₂ h12
    have hsq1 : 0 < Real.sqrt E₁ := Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hE₁])
    have hsq2 : 0 < Real.sqrt E₂ := Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hE₂])
    have hlt : Real.sqrt E₁ < Real.sqrt E₂ := Real.sqrt_lt_sqrt (by linarith [Set.mem_Ici.mp hE₁]) h12
    dsimp [w]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hw_pos : ∀ E ∈ Set.Ici (50 : ℝ), 0 < w E := by
    intro E hE
    have hsq : 0 < Real.sqrt E := Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hE])
    dsimp [w]; positivity
  -- Term 1: 1 + 1/(4 √E) is strictly antitone on [50, ∞)
  have ht1 : StrictAntiOn (fun E : ℝ => 1 + 1 / (4 * Real.sqrt E)) (Set.Ici (50 : ℝ)) := by
    intro E₁ hE₁ E₂ hE₂ h12
    have hsq1 : 0 < Real.sqrt E₁ := Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp hE₁])
    have hlt : Real.sqrt E₁ < Real.sqrt E₂ := Real.sqrt_lt_sqrt (by linarith [Set.mem_Ici.mp hE₁]) h12
    have h1 : 1 / (4 * Real.sqrt E₂) < 1 / (4 * Real.sqrt E₁) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith
  -- Term 2: f2(v) = (v/(2 a0) + 1/(4 a0^2 v)) exp(-a0 v^2) is antitone on (0, ∞)
  set a0 : ℝ := 90 / 113
  have ha0 : 0 < a0 := by dsimp [a0]; norm_num
  let f2 : ℝ → ℝ := fun v => (v / (2 * a0) + 1 / (4 * a0 ^ 2 * v)) * Real.exp (-a0 * v ^ 2)
  have hf2_anti : AntitoneOn f2 (Set.Ioi (0 : ℝ)) := by
    have hderiv : ∀ v : ℝ, 0 < v →
        HasDerivAt f2 (-(v ^ 2 + 1 / (4 * a0 ^ 2 * v ^ 2)) * Real.exp (-a0 * v ^ 2)) v := by
      intro v hv
      have d1 : HasDerivAt (fun s : ℝ => s / (2 * a0)) (1 / (2 * a0)) v := by
        simpa using (hasDerivAt_id v).div_const (2 * a0)
      have d2 : HasDerivAt (fun s : ℝ => 1 / (4 * a0 ^ 2 * s)) (-(1 / (4 * a0 ^ 2 * v ^ 2))) v := by
        have hden : HasDerivAt (fun s : ℝ => 4 * a0 ^ 2 * s) (4 * a0 ^ 2) v := by
          simpa using (hasDerivAt_id v).const_mul (4 * a0 ^ 2)
        have hq := (hasDerivAt_const v (1 : ℝ)).fun_div hden (by positivity)
        refine hq.congr_deriv ?_; field_simp [ha0.ne', hv.ne']; ring
      have dexp : HasDerivAt (fun s : ℝ => Real.exp (-a0 * s ^ 2))
          ((-2 * a0 * v) * Real.exp (-a0 * v ^ 2)) v := by
        have harg : HasDerivAt (fun s : ℝ => -a0 * s ^ 2) (-2 * a0 * v) v := by
          have := (hasDerivAt_pow 2 v).const_mul (-a0)
          refine this.congr_deriv ?_; ring
        refine harg.exp.congr_deriv ?_; ring
      refine ((d1.fun_add d2).fun_mul dexp).congr_deriv ?_
      field_simp [ha0.ne', hv.ne']; ring
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · intro v hv; exact (hderiv v hv).continuousAt.continuousWithinAt
    · intro v hv
      have hv0 : 0 < v := by simpa [interior_Ioi] using hv
      exact (hderiv v hv0).differentiableAt.differentiableWithinAt
    · intro v hv
      have hv0 : 0 < v := by simpa [interior_Ioi] using hv
      rw [(hderiv v hv0).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have : 0 ≤ v ^ 2 + 1 / (4 * a0 ^ 2 * v ^ 2) := by positivity
      linarith
  -- Term 3: f3(x) = (1 + x) exp(-x) is antitone on [0, ∞)
  let f3 : ℝ → ℝ := fun x => (1 + x) * Real.exp (-x)
  have hf3_anti : AntitoneOn f3 (Set.Ici (0 : ℝ)) := by
    have hderiv : ∀ x : ℝ, HasDerivAt f3 (-x * Real.exp (-x)) x := by
      intro x
      have d1 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
      have d2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x := by
        have := (hasDerivAt_id' x).fun_neg.exp
        refine this.congr_deriv ?_; ring
      refine (d1.fun_mul d2).congr_deriv ?_; ring
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro x _; exact (hderiv x).continuousAt.continuousWithinAt
    · intro x _; exact (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      rw [(hderiv x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  -- Term 4 & Term 5 helper: E ↦ (E^(3/2)/(E - c)) * r^(E - c) is antitone on [50, ∞) when log(1/r) > 3/100
  have htail_anti : ∀ (c r : ℝ), 0 ≤ c → c ≤ 2 → 0 < r → r < 1 →
      (3 / 100 : ℝ) < -Real.log r →
      AntitoneOn (fun E : ℝ => (E ^ ((3 : ℝ) / 2) / (E - c)) * r ^ (E - c)) (Set.Ici (50 : ℝ)) := by
    intro c r hc0 hc2 hr0 hr1 hlogr
    let h : ℝ → ℝ := fun E => (E ^ ((3 : ℝ) / 2) / (E - c)) * r ^ (E - c)
    have hderiv : ∀ E : ℝ, 50 ≤ E →
        HasDerivAt h (h E * (3 / (2 * E) - 1 / (E - c) + Real.log r)) E := by
      intro E hE
      have hE0 : 0 < E := by linarith
      have hEc : 0 < E - c := by linarith
      have d1 : HasDerivAt (fun s : ℝ => s ^ ((3 : ℝ) / 2)) ((3 / 2 : ℝ) * E ^ ((1 : ℝ) / 2)) E := by
        have := hasDerivAt_rpow_const_of_pos (p := (3 : ℝ) / 2) (hasDerivAt_id' E) hE0
        refine this.congr_deriv ?_; norm_num
      have d2 : HasDerivAt (fun s : ℝ => s - c) 1 E := by
        simpa using (hasDerivAt_id' E).fun_sub (hasDerivAt_const E c)
      have dq := d1.fun_div d2 hEc.ne'
      have d3 : HasDerivAt (fun s : ℝ => r ^ (s - c)) (r ^ (E - c) * Real.log r) E := by
        have hrew : (fun s : ℝ => r ^ (s - c)) = (fun s : ℝ => Real.exp ((s - c) * Real.log r)) := by
          funext s; rw [Real.rpow_def_of_pos hr0, mul_comm]
        rw [hrew]
        have harg : HasDerivAt (fun s : ℝ => (s - c) * Real.log r) (Real.log r) E := by
          simpa using d2.mul_const (Real.log r)
        have hexp := harg.exp
        refine hexp.congr_deriv ?_
        rw [mul_comm (E - c) (Real.log r), ← Real.rpow_def_of_pos hr0]
      refine (dq.fun_mul d3).congr_deriv ?_
      have hE32 : E ^ ((3 : ℝ) / 2) = E * E ^ ((1 : ℝ) / 2) := by
        rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hE0, Real.rpow_one]
      dsimp [h]; rw [hE32]
      field_simp [hE0.ne', hEc.ne']
    refine antitoneOn_of_deriv_nonpos (convex_Ici 50) ?_ ?_ ?_
    · intro E hE; exact (hderiv E hE).continuousAt.continuousWithinAt
    · intro E hE
      have hE' : 50 ≤ E := le_of_lt (by simpa [interior_Ici] using hE)
      exact (hderiv E hE').differentiableAt.differentiableWithinAt
    · intro E hE
      have hE' : 50 ≤ E := le_of_lt (by simpa [interior_Ici] using hE)
      have hE0 : 0 < E := by linarith
      have hEc : 0 < E - c := by linarith
      rw [(hderiv E hE').deriv]
      have hh0 : 0 ≤ h E := by dsimp [h]; positivity
      refine mul_nonpos_of_nonneg_of_nonpos hh0 ?_
      have h1 : 3 / (2 * E) ≤ 3 / 100 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h2 : 0 < 1 / (E - c) := by positivity
      linarith
  have ht4 : AntitoneOn (fun E : ℝ => (E ^ ((3 : ℝ) / 2) / (E - 1)) * (54 / 59 : ℝ) ^ (E - 1)) (Set.Ici 50) := by
    refine htail_anti 1 (54 / 59) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [← Real.log_inv, show (54 / 59 : ℝ)⁻¹ = 1 + 5 / 54 by norm_num]
    have h := div_one_add_half_le_log (by norm_num : (0 : ℝ) ≤ 5 / 54)
    linarith
  have ht5 : AntitoneOn (fun E : ℝ => (E ^ ((3 : ℝ) / 2) / (E - 2)) * (25 / 31 : ℝ) ^ (E - 2)) (Set.Ici 50) := by
    refine htail_anti 2 (25 / 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [← Real.log_inv, show (25 / 31 : ℝ)⁻¹ = 1 + 6 / 25 by norm_num]
    have h := div_one_add_half_le_log (by norm_num : (0 : ℝ) ≤ 6 / 25)
    linarith
  -- Combine all 5 terms
  intro E₁ hE₁ E₂ hE₂ h12
  have hE1_pos : 0 < E₁ := by linarith [Set.mem_Ici.mp hE₁]
  have hE2_pos : 0 < E₂ := by linarith [Set.mem_Ici.mp hE₂]
  have hrew : ∀ E : ℝ, 0 < E → C_var_cf E =
      (1 + 1 / (4 * Real.sqrt E)) +
      (56 / 27 : ℝ) * f2 (w E) +
      (56 / 27 : ℝ) * (57 / 8 : ℝ) / (2 * a0 ^ 2) * (1 / Real.sqrt E) * f3 (a0 * (w E) ^ 2) +
      (224 / 45 : ℝ) * ((E ^ ((3 : ℝ) / 2) / (E - 1)) * (54 / 59 : ℝ) ^ (E - 1)) +
      (10000 / 2401 : ℝ) * ((E ^ ((3 : ℝ) / 2) / (E - 2)) * (25 / 31 : ℝ) ^ (E - 2)) := by
    intro E hE
    unfold C_var_cf; dsimp only [f2, f3, w, u0_var]
    have hE32 : E ^ ((3 : ℝ) / 2) = E * Real.sqrt E := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hE, Real.rpow_one, Real.sqrt_eq_rpow]
    have hsq : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE.le
    have hsq_pos : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
    have harg : -(a0 * E) * (2 / (Real.sqrt E + 2)) ^ 2 = -a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hE.le]; ring
    have harg2 : a0 * E * (2 / (Real.sqrt E + 2)) ^ 2 = a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hE.le]; ring
    rw [harg, harg2, hE32]
    have hm1 : E * Real.sqrt E * (2 / (Real.sqrt E + 2) / (2 * (a0 * E)) +
        1 / (4 * (a0 * E) ^ 2 * (2 / (Real.sqrt E + 2)))) =
        (2 * Real.sqrt E / (Real.sqrt E + 2)) / (2 * a0) +
        1 / (4 * a0 ^ 2 * (2 * Real.sqrt E / (Real.sqrt E + 2))) := by
      field_simp [hE.ne', hsq_pos.ne', ha0.ne', (by linarith : Real.sqrt E + 2 ≠ 0)]
      nlinarith
    have hm2 : E * Real.sqrt E * ((57 / 8 : ℝ) * ((1 + a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) /
        (2 * (a0 * E) ^ 2))) =
        (57 / 8 : ℝ) / (2 * a0 ^ 2) * (1 / Real.sqrt E) *
        (1 + a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) := by
      field_simp [hE.ne', hsq_pos.ne', ha0.ne', (by linarith : Real.sqrt E + 2 ≠ 0)]
      nlinarith
    have hdist : (56 / 27 : ℝ) * (E * Real.sqrt E) *
        (2 / (Real.sqrt E + 2) / (2 * (a0 * E)) + 1 / (4 * (a0 * E) ^ 2 * (2 / (Real.sqrt E + 2))) +
          (57 / 8 : ℝ) * ((1 + a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) / (2 * (a0 * E) ^ 2))) *
        Real.exp (-a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) =
        (56 / 27 : ℝ) * ((2 * Real.sqrt E / (Real.sqrt E + 2)) / (2 * a0) +
          1 / (4 * a0 ^ 2 * (2 * Real.sqrt E / (Real.sqrt E + 2)))) *
          Real.exp (-a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) +
        (56 / 27 : ℝ) * (57 / 8 : ℝ) / (2 * a0 ^ 2) * (1 / Real.sqrt E) *
          ((1 + a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) *
            Real.exp (-a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2)) := by
      have h1 : (E * Real.sqrt E) *
          (2 / (Real.sqrt E + 2) / (2 * (a0 * E)) + 1 / (4 * (a0 * E) ^ 2 * (2 / (Real.sqrt E + 2))) +
            (57 / 8 : ℝ) * ((1 + a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) / (2 * (a0 * E) ^ 2))) =
          (E * Real.sqrt E) *
            (2 / (Real.sqrt E + 2) / (2 * (a0 * E)) + 1 / (4 * (a0 * E) ^ 2 * (2 / (Real.sqrt E + 2)))) +
          (E * Real.sqrt E) *
            ((57 / 8 : ℝ) * ((1 + a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) / (2 * (a0 * E) ^ 2))) := by
        ring
      rw [mul_assoc (56 / 27 : ℝ), h1, hm1, hm2]; ring
    rw [show (90 / 113 : ℝ) = a0 by rfl, hdist,
        show -(a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) =
          -a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2 by ring]
    ring
  rw [hrew E₁ hE1_pos, hrew E₂ hE2_pos]
  have hs1 := ht1 hE₁ hE₂ h12
  have hw12 : w E₁ < w E₂ := hw_mono hE₁ hE₂ h12
  have hs2 : f2 (w E₂) ≤ f2 (w E₁) := hf2_anti (hw_pos E₁ hE₁) (hw_pos E₂ hE₂) hw12.le
  have hs3 : (1 / Real.sqrt E₂) * f3 (a0 * (w E₂) ^ 2) ≤ (1 / Real.sqrt E₁) * f3 (a0 * (w E₁) ^ 2) := by
    have ha1 : 1 / Real.sqrt E₂ ≤ 1 / Real.sqrt E₁ :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hE1_pos) (Real.sqrt_le_sqrt h12.le)
    have hw1_pos := hw_pos E₁ hE₁
    have ha2 : f3 (a0 * (w E₂) ^ 2) ≤ f3 (a0 * (w E₁) ^ 2) :=
      hf3_anti (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw1_pos.le hw12.le 2) ha0.le)
    exact mul_le_mul ha1 ha2 (by dsimp [f3]; positivity) (by positivity)
  have hs4 := ht4 hE₁ hE₂ h12.le
  have hs5 := ht5 hE₁ hE₂ h12.le
  linarith

/-- Helper: evaluate upper bound on `C_var_cf E` from rational brackets on `√E` and `exp(-a_0 w^2)`. -/
lemma C_var_cf_eval_ub {E sq_lo sq_hi exp_ub t4_ub t5_ub : ℝ}
    (hE : 50 ≤ E)
    (hsq_lo_pos : 0 < sq_lo) (hsq_lo : sq_lo ≤ Real.sqrt E) (hsq_hi : Real.sqrt E ≤ sq_hi)
    (hexp : Real.exp (-(90 / 113 : ℝ) * (2 * sq_lo / (sq_lo + 2)) ^ 2) ≤ exp_ub)
    (ht4 : (E * sq_hi / (E - 1)) * (54 / 59 : ℝ) ^ (E - 1) ≤ t4_ub)
    (ht5 : (E * sq_hi / (E - 2)) * (25 / 31 : ℝ) ^ (E - 2) ≤ t5_ub) :
    let a0 : ℝ := 90 / 113
    let w_lo : ℝ := 2 * sq_lo / (sq_lo + 2)
    let w_hi : ℝ := 2 * sq_hi / (sq_hi + 2)
    C_var_cf E ≤
      1 + 1 / (4 * sq_lo) +
      (56 / 27 : ℝ) *
        (w_hi / (2 * a0) + 1 / (4 * a0 ^ 2 * w_lo) +
          (57 / 8 : ℝ) * ((1 + a0 * w_hi ^ 2) / (2 * a0 ^ 2 * sq_lo))) * exp_ub +
      (224 / 45 : ℝ) * t4_ub + (10000 / 2401 : ℝ) * t5_ub := by
  intro a0 w_lo w_hi
  have hE_pos : 0 < E := by linarith
  have hsq_pos : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE_pos
  have hw_lo_le : w_lo ≤ 2 * Real.sqrt E / (Real.sqrt E + 2) := by
    dsimp [w_lo]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hw_le_hi : 2 * Real.sqrt E / (Real.sqrt E + 2) ≤ w_hi := by
    dsimp [w_hi]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hw_lo_pos : 0 < w_lo := by dsimp [w_lo]; positivity
  have hw_pos : 0 < 2 * Real.sqrt E / (Real.sqrt E + 2) := by positivity
  have hE32 : E ^ ((3 : ℝ) / 2) = E * Real.sqrt E := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hE_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
  have hE32_le : E ^ ((3 : ℝ) / 2) ≤ E * sq_hi := by rw [hE32]; nlinarith
  have h1 : 1 / (4 * Real.sqrt E) ≤ 1 / (4 * sq_lo) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hexp_le : Real.exp (-(a0 * E) * (u0_var E) ^ 2) ≤ exp_ub := by
    have heq : -(a0 * E) * (u0_var E) ^ 2 = -a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2 := by
      unfold u0_var; rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hE_pos.le]; ring
    rw [heq]
    have hle : Real.exp (-a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) ≤
        Real.exp (-a0 * w_lo ^ 2) := Real.exp_le_exp.mpr (by dsimp [a0]; nlinarith)
    exact le_trans hle hexp
  have hmain_eq : E ^ ((3 : ℝ) / 2) *
      (u0_var E / (2 * (a0 * E)) + 1 / (4 * (a0 * E) ^ 2 * u0_var E) +
        (57 / 8 : ℝ) * ((1 + a0 * E * (u0_var E) ^ 2) / (2 * (a0 * E) ^ 2))) =
      (2 * Real.sqrt E / (Real.sqrt E + 2)) / (2 * a0) +
      1 / (4 * a0 ^ 2 * (2 * Real.sqrt E / (Real.sqrt E + 2))) +
      (57 / 8 : ℝ) * ((1 + a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) / (2 * a0 ^ 2 * Real.sqrt E)) := by
    rw [hE32]; unfold u0_var
    have ha0 : a0 ≠ 0 := by dsimp [a0]; norm_num
    field_simp [hE_pos.ne', hsq_pos.ne', ha0, (by linarith : Real.sqrt E + 2 ≠ 0)]
    rw [Real.sq_sqrt hE_pos.le]; ring
  have hmain_le : E ^ ((3 : ℝ) / 2) *
      (u0_var E / (2 * (a0 * E)) + 1 / (4 * (a0 * E) ^ 2 * u0_var E) +
        (57 / 8 : ℝ) * ((1 + a0 * E * (u0_var E) ^ 2) / (2 * (a0 * E) ^ 2))) ≤
      w_hi / (2 * a0) + 1 / (4 * a0 ^ 2 * w_lo) +
        (57 / 8 : ℝ) * ((1 + a0 * w_hi ^ 2) / (2 * a0 ^ 2 * sq_lo)) := by
    rw [hmain_eq]
    have ha0 : 0 < a0 := by dsimp [a0]; norm_num
    have hp1 : (2 * Real.sqrt E / (Real.sqrt E + 2)) / (2 * a0) ≤ w_hi / (2 * a0) :=
      div_le_div_of_nonneg_right hw_le_hi (by positivity)
    have hp2 : 1 / (4 * a0 ^ 2 * (2 * Real.sqrt E / (Real.sqrt E + 2))) ≤ 1 / (4 * a0 ^ 2 * w_lo) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hp3 : (1 + a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2) / (2 * a0 ^ 2 * Real.sqrt E) ≤
        (1 + a0 * w_hi ^ 2) / (2 * a0 ^ 2 * sq_lo) := by
      have hnum : 1 + a0 * (2 * Real.sqrt E / (Real.sqrt E + 2)) ^ 2 ≤ 1 + a0 * w_hi ^ 2 := by nlinarith
      have hden : 2 * a0 ^ 2 * sq_lo ≤ 2 * a0 ^ 2 * Real.sqrt E := by nlinarith
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    linarith
  have hterm4 : E ^ ((3 : ℝ) / 2) / (E - 1) * (54 / 59 : ℝ) ^ (E - 1) ≤ t4_ub := by
    have hle : E ^ ((3 : ℝ) / 2) / (E - 1) ≤ E * sq_hi / (E - 1) :=
      div_le_div_of_nonneg_right hE32_le (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by norm_num) _)) ht4
  have hterm5 : E ^ ((3 : ℝ) / 2) / (E - 2) * (25 / 31 : ℝ) ^ (E - 2) ≤ t5_ub := by
    have hle : E ^ ((3 : ℝ) / 2) / (E - 2) ≤ E * sq_hi / (E - 2) :=
      div_le_div_of_nonneg_right hE32_le (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by norm_num) _)) ht5
  unfold C_var_cf
  dsimp only
  have ha0_pos : 0 < a0 := by dsimp [a0]; norm_num
  have hw_hi_pos : 0 < w_hi := lt_of_lt_of_le hw_pos hw_le_hi
  have hmain_pos : 0 ≤ E ^ ((3 : ℝ) / 2) *
      (u0_var E / (2 * (a0 * E)) + 1 / (4 * (a0 * E) ^ 2 * u0_var E) +
        (57 / 8 : ℝ) * ((1 + a0 * E * (u0_var E) ^ 2) / (2 * (a0 * E) ^ 2))) := by
    rw [hmain_eq]; positivity
  have hprod := mul_le_mul hmain_le hexp_le (Real.exp_pos _).le (by positivity)
  have h56 : (56 / 27 : ℝ) * E ^ ((3 : ℝ) / 2) *
      (u0_var E / (2 * (a0 * E)) + 1 / (4 * (a0 * E) ^ 2 * u0_var E) +
        (57 / 8 : ℝ) * ((1 + a0 * E * (u0_var E) ^ 2) / (2 * (a0 * E) ^ 2))) *
      Real.exp (-(a0 * E) * (u0_var E) ^ 2) ≤
      (56 / 27 : ℝ) * (w_hi / (2 * a0) + 1 / (4 * a0 ^ 2 * w_lo) +
        (57 / 8 : ℝ) * ((1 + a0 * w_hi ^ 2) / (2 * a0 ^ 2 * sq_lo))) * exp_ub := by
    have := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 56 / 27)
    linarith
  have ht4_mul : (224 / 45 : ℝ) * (E ^ ((3 : ℝ) / 2) / (E - 1)) * (54 / 59 : ℝ) ^ (E - 1) ≤
      (224 / 45 : ℝ) * t4_ub := by
    have := mul_le_mul_of_nonneg_left hterm4 (by norm_num : (0 : ℝ) ≤ 224 / 45)
    linarith
  have ht5_mul : (10000 / 2401 : ℝ) * (E ^ ((3 : ℝ) / 2) / (E - 2)) * (25 / 31 : ℝ) ^ (E - 2) ≤
      (10000 / 2401 : ℝ) * t5_ub := by
    have := mul_le_mul_of_nonneg_left hterm5 (by norm_num : (0 : ℝ) ≤ 10000 / 2401)
    linarith
  change 1 + 1 / (4 * Real.sqrt E) +
      (56 / 27 : ℝ) * E ^ ((3 : ℝ) / 2) *
        (u0_var E / (2 * (a0 * E)) + 1 / (4 * (a0 * E) ^ 2 * u0_var E) +
          (57 / 8 : ℝ) * ((1 + a0 * E * (u0_var E) ^ 2) / (2 * (a0 * E) ^ 2))) *
        Real.exp (-(a0 * E) * (u0_var E) ^ 2) +
      (224 / 45 : ℝ) * (E ^ ((3 : ℝ) / 2) / (E - 1)) * (54 / 59 : ℝ) ^ (E - 1) +
      (10000 / 2401 : ℝ) * (E ^ ((3 : ℝ) / 2) / (E - 2)) * (25 / 31 : ℝ) ^ (E - 2) ≤ _
  linarith

/-- Helper: `exp (-x) ≤ 1 / (∑_{i < k} x^i / i!)` for `x ≥ 0`. -/
lemma exp_neg_le_of_taylor {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (k : ℕ)
    (hsum : 1 / b ≤ ∑ i ∈ Finset.range k, x ^ i / (i.factorial : ℝ)) :
    Real.exp (-x) ≤ b := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos x)]
  have h1 := Real.sum_le_exp_of_nonneg hx k
  have h2 : 1 / b ≤ Real.exp x := le_trans hsum h1
  have h3 := (div_le_iff₀ hb).mp h2
  linarith

/-- Checkpoint 1: `C_var_cf 50 < 2.58` (exact value `2.571429`). -/
theorem C_var_cf_50_lt : C_var_cf 50 < 2.58 := by
  have hlo : (707 / 100 : ℝ) ≤ Real.sqrt 50 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hhi : Real.sqrt 50 ≤ 708 / 100 := by rw [Real.sqrt_le_iff]; norm_num
  have hexp : Real.exp (-(90 / 113 : ℝ) * (2 * (707 / 100) / (707 / 100 + 2)) ^ 2) ≤ 1445 / 10000 := by
    have harg : -(90 / 113 : ℝ) * (2 * (707 / 100) / (707 / 100 + 2)) ^ 2 =
        -((90 / 113 : ℝ) * (2 * (707 / 100) / (707 / 100 + 2)) ^ 2) := by ring
    rw [harg]
    refine exp_neg_le_of_taylor (by positivity) (by norm_num) 9 ?_
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have ht4 : (50 * (708 / 100 : ℝ) / (50 - 1)) * (54 / 59 : ℝ) ^ ((50 : ℝ) - 1) ≤ 95 / 1000 := by
    rw [show (50 : ℝ) - 1 = (49 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have ht5 : (50 * (708 / 100 : ℝ) / (50 - 2)) * (25 / 31 : ℝ) ^ ((50 : ℝ) - 2) ≤ 3 / 10000 := by
    rw [show (50 : ℝ) - 2 = (48 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hub := C_var_cf_eval_ub (by norm_num : (50 : ℝ) ≤ 50) (by norm_num) hlo hhi hexp ht4 ht5
  dsimp only at hub
  have hnum : (1 : ℝ) + 1 / (4 * (707 / 100)) +
      (56 / 27 : ℝ) *
        ((2 * (708 / 100) / (708 / 100 + 2)) / (2 * (90 / 113)) +
          1 / (4 * (90 / 113) ^ 2 * (2 * (707 / 100) / (707 / 100 + 2))) +
          (57 / 8 : ℝ) * ((1 + (90 / 113) * (2 * (708 / 100) / (708 / 100 + 2)) ^ 2) /
            (2 * (90 / 113) ^ 2 * (707 / 100)))) * (1445 / 10000) +
      (224 / 45 : ℝ) * (95 / 1000) + (10000 / 2401 : ℝ) * (3 / 10000) < 2.58 := by norm_num
  linarith

/-- Checkpoint 2: `C_var_cf 120.8 < 1.66`. -/
theorem C_var_cf_120_8_lt : C_var_cf 120.8 < 1.66 := by
  have hlo : (1099 / 100 : ℝ) ≤ Real.sqrt 120.8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hhi : Real.sqrt 120.8 ≤ 11 := by rw [Real.sqrt_le_iff]; norm_num
  have hexp : Real.exp (-(90 / 113 : ℝ) * (2 * (1099 / 100) / (1099 / 100 + 2)) ^ 2) ≤ 1026 / 10000 := by
    have harg : -(90 / 113 : ℝ) * (2 * (1099 / 100) / (1099 / 100 + 2)) ^ 2 =
        -((90 / 113 : ℝ) * (2 * (1099 / 100) / (1099 / 100 + 2)) ^ 2) := by ring
    rw [harg]
    refine exp_neg_le_of_taylor (by positivity) (by norm_num) 11 ?_
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have ht4 : (120.8 * (11 : ℝ) / (120.8 - 1)) * (54 / 59 : ℝ) ^ ((120.8 : ℝ) - 1) ≤ 35 / 100000 := by
    have h1 : (54 / 59 : ℝ) ^ ((120.8 : ℝ) - 1) ≤ (54 / 59 : ℝ) ^ (119 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (120.8 * (11 : ℝ) / (120.8 - 1)) * (54 / 59 : ℝ) ^ (119 : ℕ) ≤ 35 / 100000 := by norm_num
    nlinarith
  have ht5 : (120.8 * (11 : ℝ) / (120.8 - 2)) * (25 / 31 : ℝ) ^ ((120.8 : ℝ) - 2) ≤ 1 / 100000 := by
    have h1 : (25 / 31 : ℝ) ^ ((120.8 : ℝ) - 2) ≤ (25 / 31 : ℝ) ^ (75 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (120.8 * (11 : ℝ) / (120.8 - 2)) * (25 / 31 : ℝ) ^ (75 : ℕ) ≤ 1 / 100000 := by norm_num
    nlinarith
  have hub := C_var_cf_eval_ub (by norm_num : (50 : ℝ) ≤ 120.8) (by norm_num) hlo hhi hexp ht4 ht5
  dsimp only at hub
  have hnum : (1 : ℝ) + 1 / (4 * (1099 / 100)) +
      (56 / 27 : ℝ) *
        ((2 * (11 : ℝ) / (11 + 2)) / (2 * (90 / 113)) +
          1 / (4 * (90 / 113) ^ 2 * (2 * (1099 / 100) / (1099 / 100 + 2))) +
          (57 / 8 : ℝ) * ((1 + (90 / 113) * (2 * (11 : ℝ) / (11 + 2)) ^ 2) /
            (2 * (90 / 113) ^ 2 * (1099 / 100)))) * (1026 / 10000) +
      (224 / 45 : ℝ) * (35 / 100000) + (10000 / 2401 : ℝ) * (1 / 100000) < 1.66 := by norm_num
  linarith

/-- Checkpoint 3: `C_var_cf 240 < 1.46` (exact value `1.459743`). -/
theorem C_var_cf_240_lt : C_var_cf 240 < 1.46 := by
  have hlo : (154919 / 10000 : ℝ) ≤ Real.sqrt 240 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hhi : Real.sqrt 240 ≤ 15492 / 1000 := by rw [Real.sqrt_le_iff]; norm_num
  have hexp : Real.exp (-(90 / 113 : ℝ) * (2 * (154919 / 10000) / (154919 / 10000 + 2)) ^ 2) ≤ 822 / 10000 := by
    have harg : -(90 / 113 : ℝ) * (2 * (154919 / 10000) / (154919 / 10000 + 2)) ^ 2 =
        -((90 / 113 : ℝ) * (2 * (154919 / 10000) / (154919 / 10000 + 2)) ^ 2) := by ring
    rw [harg]
    refine exp_neg_le_of_taylor (by positivity) (by norm_num) 13 ?_
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have ht4 : (240 * (15492 / 1000 : ℝ) / (240 - 1)) * (54 / 59 : ℝ) ^ ((240 : ℝ) - 1) ≤ 1 / 100000 := by
    have h1 : (54 / 59 : ℝ) ^ ((240 : ℝ) - 1) ≤ (54 / 59 : ℝ) ^ (175 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (240 * (15492 / 1000 : ℝ) / (240 - 1)) * (54 / 59 : ℝ) ^ (175 : ℕ) ≤ 1 / 100000 := by norm_num
    nlinarith
  have ht5 : (240 * (15492 / 1000 : ℝ) / (240 - 2)) * (25 / 31 : ℝ) ^ ((240 : ℝ) - 2) ≤ 1 / 100000 := by
    have h1 : (25 / 31 : ℝ) ^ ((240 : ℝ) - 2) ≤ (25 / 31 : ℝ) ^ (75 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (240 * (15492 / 1000 : ℝ) / (240 - 2)) * (25 / 31 : ℝ) ^ (75 : ℕ) ≤ 1 / 100000 := by norm_num
    nlinarith
  have hub := C_var_cf_eval_ub (by norm_num : (50 : ℝ) ≤ 240) (by norm_num) hlo hhi hexp ht4 ht5
  dsimp only at hub
  have hnum : (1 : ℝ) + 1 / (4 * (154919 / 10000)) +
      (56 / 27 : ℝ) *
        ((2 * (15492 / 1000) / (15492 / 1000 + 2)) / (2 * (90 / 113)) +
          1 / (4 * (90 / 113) ^ 2 * (2 * (154919 / 10000) / (154919 / 10000 + 2))) +
          (57 / 8 : ℝ) * ((1 + (90 / 113) * (2 * (15492 / 1000) / (15492 / 1000 + 2)) ^ 2) /
            (2 * (90 / 113) ^ 2 * (154919 / 10000)))) * (822 / 10000) +
      (224 / 45 : ℝ) * (1 / 100000) + (10000 / 2401 : ℝ) * (1 / 100000) < 1.46 := by norm_num
  linarith

/-- Checkpoint 4: `C_var_cf 440 < 1.36` (exact value `1.353094`). -/
theorem C_var_cf_440_lt : C_var_cf 440 < 1.36 := by
  have hlo : (2097 / 100 : ℝ) ≤ Real.sqrt 440 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hhi : Real.sqrt 440 ≤ 2098 / 100 := by rw [Real.sqrt_le_iff]; norm_num
  have hexp : Real.exp (-(90 / 113 : ℝ) * (2 * (2097 / 100) / (2097 / 100 + 2)) ^ 2) ≤ 705 / 10000 := by
    have harg : -(90 / 113 : ℝ) * (2 * (2097 / 100) / (2097 / 100 + 2)) ^ 2 =
        -((90 / 113 : ℝ) * (2 * (2097 / 100) / (2097 / 100 + 2)) ^ 2) := by ring
    rw [harg]
    refine exp_neg_le_of_taylor (by positivity) (by norm_num) 12 ?_
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have ht4 : (440 * (2098 / 100 : ℝ) / (440 - 1)) * (54 / 59 : ℝ) ^ ((440 : ℝ) - 1) ≤ 1 / 100000 := by
    have h1 : (54 / 59 : ℝ) ^ ((440 : ℝ) - 1) ≤ (54 / 59 : ℝ) ^ (180 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (440 * (2098 / 100 : ℝ) / (440 - 1)) * (54 / 59 : ℝ) ^ (180 : ℕ) ≤ 1 / 100000 := by norm_num
    nlinarith
  have ht5 : (440 * (2098 / 100 : ℝ) / (440 - 2)) * (25 / 31 : ℝ) ^ ((440 : ℝ) - 2) ≤ 1 / 100000 := by
    have h1 : (25 / 31 : ℝ) ^ ((440 : ℝ) - 2) ≤ (25 / 31 : ℝ) ^ (75 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (440 * (2098 / 100 : ℝ) / (440 - 2)) * (25 / 31 : ℝ) ^ (75 : ℕ) ≤ 1 / 100000 := by norm_num
    nlinarith
  have hub := C_var_cf_eval_ub (by norm_num : (50 : ℝ) ≤ 440) (by norm_num) hlo hhi hexp ht4 ht5
  dsimp only at hub
  have hnum : (1 : ℝ) + 1 / (4 * (2097 / 100)) +
      (56 / 27 : ℝ) *
        ((2 * (2098 / 100) / (2098 / 100 + 2)) / (2 * (90 / 113)) +
          1 / (4 * (90 / 113) ^ 2 * (2 * (2097 / 100) / (2097 / 100 + 2))) +
          (57 / 8 : ℝ) * ((1 + (90 / 113) * (2 * (2098 / 100) / (2098 / 100 + 2)) ^ 2) /
            (2 * (90 / 113) ^ 2 * (2097 / 100)))) * (705 / 10000) +
      (224 / 45 : ℝ) * (1 / 100000) + (10000 / 2401 : ℝ) * (1 / 100000) < 1.36 := by norm_num
  linarith

/-- Checkpoint 5: `C_var_cf 500 < 1.34` (exact value `1.335812`). -/
theorem C_var_cf_500_lt : C_var_cf 500 < 1.34 := by
  have hlo : (2236 / 100 : ℝ) ≤ Real.sqrt 500 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hhi : Real.sqrt 500 ≤ 2237 / 100 := by rw [Real.sqrt_le_iff]; norm_num
  have hexp : Real.exp (-(90 / 113 : ℝ) * (2 * (2236 / 100) / (2236 / 100 + 2)) ^ 2) ≤ 684 / 10000 := by
    have harg : -(90 / 113 : ℝ) * (2 * (2236 / 100) / (2236 / 100 + 2)) ^ 2 =
        -((90 / 113 : ℝ) * (2 * (2236 / 100) / (2236 / 100 + 2)) ^ 2) := by ring
    rw [harg]
    refine exp_neg_le_of_taylor (by positivity) (by norm_num) 12 ?_
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have ht4 : (500 * (2237 / 100 : ℝ) / (500 - 1)) * (54 / 59 : ℝ) ^ ((500 : ℝ) - 1) ≤ 1 / 100000 := by
    have h1 : (54 / 59 : ℝ) ^ ((500 : ℝ) - 1) ≤ (54 / 59 : ℝ) ^ (180 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (500 * (2237 / 100 : ℝ) / (500 - 1)) * (54 / 59 : ℝ) ^ (180 : ℕ) ≤ 1 / 100000 := by norm_num
    nlinarith
  have ht5 : (500 * (2237 / 100 : ℝ) / (500 - 2)) * (25 / 31 : ℝ) ^ ((500 : ℝ) - 2) ≤ 1 / 100000 := by
    have h1 : (25 / 31 : ℝ) ^ ((500 : ℝ) - 2) ≤ (25 / 31 : ℝ) ^ (75 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (500 * (2237 / 100 : ℝ) / (500 - 2)) * (25 / 31 : ℝ) ^ (75 : ℕ) ≤ 1 / 100000 := by norm_num
    nlinarith
  have hub := C_var_cf_eval_ub (by norm_num : (50 : ℝ) ≤ 500) (by norm_num) hlo hhi hexp ht4 ht5
  dsimp only at hub
  have hnum : (1 : ℝ) + 1 / (4 * (2236 / 100)) +
      (56 / 27 : ℝ) *
        ((2 * (2237 / 100) / (2237 / 100 + 2)) / (2 * (90 / 113)) +
          1 / (4 * (90 / 113) ^ 2 * (2 * (2236 / 100) / (2236 / 100 + 2))) +
          (57 / 8 : ℝ) * ((1 + (90 / 113) * (2 * (2237 / 100) / (2237 / 100 + 2)) ^ 2) /
            (2 * (90 / 113) ^ 2 * (2236 / 100)))) * (684 / 10000) +
      (224 / 45 : ℝ) * (1 / 100000) + (10000 / 2401 : ℝ) * (1 / 100000) < 1.34 := by norm_num
  linarith

/-- Asymptotic limit constant `C_var_cf(∞) = 1 + (56/27)(1/a_0 + 1/(8 a_0^2)) exp(-4 a_0) < 1.125`. -/
theorem C_var_cf_asymptote_lt :
    let a0 : ℝ := 90 / 113
    1 + (56 / 27 : ℝ) * (1 / a0 + 1 / (8 * a0 ^ 2)) * Real.exp (-4 * a0) < 1.125 := by
  intro a0
  have hexp : Real.exp (-4 * a0) ≤ 4135 / 100000 := by
    rw [show -4 * a0 = -(4 * a0) by ring]
    refine exp_neg_le_of_taylor (by dsimp [a0]; norm_num) (by norm_num) 12 ?_
    dsimp [a0]; simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hnum : (1 : ℝ) + (56 / 27 : ℝ) * (1 / (90 / 113) + 1 / (8 * (90 / 113) ^ 2)) * (4135 / 100000) <
      1.125 := by norm_num
  have hpos : (0 : ℝ) ≤ (56 / 27 : ℝ) * (1 / a0 + 1 / (8 * a0 ^ 2)) := by dsimp [a0]; norm_num
  dsimp only [a0] at hexp hpos ⊢
  nlinarith

end Prop2_4_Quadrature

/-! ## Section 6: Lemma 2.5 — 5-Line Eigenbasis Perron-Alignment Reduction -/

section Lemma2_5_Perron

/-- **Lemma 2.5 (Tightened 5-Line Eigenbasis Perron-Alignment Reduction).**
From classical `λ_2(A_U) ≤ Λ` (zero projector `P_U`), `degVar G' ≤ V`, `Λ_0 := Λ / d̄ ∈ [0, 1)`,
and `s_max^2 := V / (1 - Λ_0)^2 < 1`, unconditionally deduces `CenteredSpectralCap (adjMat G')`
with cap `(Λ_0 + (1 + √V / √(1 - s_max^2)) * s_max^2) * d̄`. -/
theorem lemma2_5_perron_alignment {m : ℕ} (hm : 2 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {Λ V : ℝ} (hΛ0 : 0 ≤ Λ) (hV0 : 0 ≤ V)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hlam2 : SecondEigenvalueLe (adjMat G') Λ)
    (hvar : degVar G' ≤ V)
    (hΛ_lt : Λ / (((m : ℝ) - 1) * combDensity G' Finset.univ) < 1)
    (hsmax_lt : V / (1 - Λ / (((m : ℝ) - 1) * combDensity G' Finset.univ)) ^ 2 < 1) :
    let dbar : ℝ := ((m : ℝ) - 1) * combDensity G' Finset.univ
    let Λ₀ : ℝ := Λ / dbar
    let smax2 : ℝ := V / (1 - Λ₀) ^ 2
    CenteredSpectralCap (adjMat G')
      ((Λ₀ + (1 + Real.sqrt V / Real.sqrt (1 - smax2)) * smax2) * dbar) := by
  classical
  intro dbar Λ₀ smax2
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hdbar_pos : 0 < dbar := mul_pos (by linarith) hp'_pos
  have hΛ₀_nonneg : 0 ≤ Λ₀ := div_nonneg hΛ0 hdbar_pos.le
  have hsmax2_nonneg : 0 ≤ smax2 := div_nonneg hV0 (sq_nonneg _)
  have hcap_nonneg : 0 ≤ (Λ₀ + (1 + Real.sqrt V / Real.sqrt (1 - smax2)) * smax2) * dbar := by
    have hq0 : 0 ≤ Real.sqrt V / Real.sqrt (1 - smax2) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact mul_nonneg (add_nonneg hΛ₀_nonneg (mul_nonneg (by linarith) hsmax2_nonneg)) hdbar_pos.le
  refine ⟨hcap_nonneg, ?_⟩
  -- Rescaled symmetric matrix W = (1 / dbar) * adjMat G'
  let W : Fin m → Fin m → ℝ := fun i j => adjMat G' i j / dbar
  have hW_symm : IsSymmMat W := fun i j => by dsimp [W]; rw [adjMat_symm G' i j]
  have hW_quad : ∀ x : Fin m → ℝ, quadForm W x = quadForm (adjMat G') x / dbar := by
    intro x; unfold quadForm; dsimp [W]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have hW_matVec : ∀ x : Fin m → ℝ, ∀ i : Fin m, matVec W x i = matVec (adjMat G') x i / dbar := by
    intro x i; unfold matVec; dsimp [W]; rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hW_lam2 : EigenvalueLe W 1 Λ₀ := by
    rcases hlam2 with ⟨u, hu⟩
    refine ⟨u, fun x hx => ?_⟩
    rw [hW_quad, div_le_iff₀ hdbar_pos]
    have h1 := hu x hx
    have hrhs : Λ₀ * (∑ i : Fin m, (x i) ^ 2) * dbar = Λ * ∑ i : Fin m, (x i) ^ 2 := by
      dsimp [Λ₀]; field_simp [hdbar_pos.ne']
    linarith
  -- Spectral decomposition of W via Mathlib's Matrix.IsHermitian.eigenvectorBasis
  rcases symm_spectral_decomp W hW_symm with ⟨μ, v, horth, hparseval, _, _, hquad, hres⟩
  have hcard_gt := card_eigenvalues_gt_le W Λ₀ hW_lam2 μ v horth hquad
  set Sgt : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => Λ₀ < μ j)
  -- Unit constant vector e_0 = (1 / √m) 1_m
  let e0 : Fin m → ℝ := fun _ => 1 / Real.sqrt (m : ℝ)
  have he0_norm : ∑ i : Fin m, (e0 i) ^ 2 = 1 := by
    dsimp [e0]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow, one_pow, Real.sq_sqrt hm_pos.le]
    field_simp [hm_pos.ne']
  have he0_quad : quadForm W e0 = 1 := by
    rw [hW_quad]
    have hq : quadForm (adjMat G') e0 = (doubleEdgeCount G' Finset.univ : ℝ) / (m : ℝ) := by
      unfold quadForm; dsimp [e0]
      have hterm : ∀ i j : Fin m,
          (1 / Real.sqrt (m : ℝ)) * adjMat G' i j * (1 / Real.sqrt (m : ℝ)) =
            adjMat G' i j / (m : ℝ) := by
        intro i j
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
        rw [Real.sq_sqrt hm_pos.le]; ring
      simp_rw [hterm, ← Finset.sum_div, ← doubleEdgeCount_cast_eq_sum_adjMat]
    rw [hq]
    have hde : (doubleEdgeCount G' Finset.univ : ℝ) = (m : ℝ) * dbar := by
      dsimp [dbar, combDensity]; rw [Fintype.card_fin]
      field_simp [hm_pos.ne', (show (m : ℝ) - 1 ≠ 0 by linarith)]
    rw [hde]; field_simp [hm_pos.ne', hdbar_pos.ne']
  have he0_res : ∑ i : Fin m, (matVec W e0 i - e0 i) ^ 2 = degVar G' := by
    have hterm : ∀ i : Fin m, (matVec W e0 i - e0 i) ^ 2 = (degZ G' i) ^ 2 / (m : ℝ) := by
      intro i
      rw [hW_matVec]
      have hmv : matVec (adjMat G') e0 i = (degIn G' Finset.univ i : ℝ) / Real.sqrt (m : ℝ) := by
        unfold matVec adjMat degIn; dsimp [e0]
        rw [← Finset.sum_mul, Finset.sum_boole, mul_one_div]
      rw [hmv]
      have hsub : (degIn G' Finset.univ i : ℝ) / Real.sqrt (m : ℝ) / dbar - 1 / Real.sqrt (m : ℝ) =
          degZ G' i / Real.sqrt (m : ℝ) := by
        unfold degZ; change _ = ((degIn G' Finset.univ i : ℝ) / dbar - 1) / Real.sqrt (m : ℝ)
        ring
      rw [hsub, div_pow, Real.sq_sqrt hm_pos.le]
    simp_rw [hterm, ← Finset.sum_div]; rfl
  -- Expand e_0 in eigenbasis: c j = ⟨v j, e_0⟩
  let c : Fin m → ℝ := fun j => ∑ k : Fin m, v j k * e0 k
  have hsum_c2 : ∑ j : Fin m, (c j) ^ 2 = 1 := by
    dsimp [c]; rw [hparseval e0, he0_norm]
  -- Case split on Sgt.card ≤ 1: either Sgt = ∅ or Sgt = {j1}
  rcases Nat.eq_zero_or_pos Sgt.card with h0 | hpos
  · -- All eigenvalues ≤ Λ₀: quadForm W x ≤ Λ₀ ‖x‖² directly!
    intro x _
    have hle : quadForm W x ≤ Λ₀ * ∑ i : Fin m, (x i) ^ 2 := by
      rw [hquad x, ← hparseval x, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hj_le : μ j ≤ Λ₀ := by
        by_contra hgt; push Not at hgt
        have hmem : j ∈ Sgt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
        have := Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      exact mul_le_mul_of_nonneg_right hj_le (sq_nonneg _)
    rw [hW_quad, div_le_iff₀ hdbar_pos] at hle
    have hmon : Λ₀ ≤ Λ₀ + (1 + Real.sqrt V / Real.sqrt (1 - smax2)) * smax2 := by
      have : 0 ≤ Real.sqrt V / Real.sqrt (1 - smax2) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hx2 : 0 ≤ ∑ i : Fin m, (x i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmon hdbar_pos.le) hx2
    linarith
  · -- Exactly one eigenvalue j1 has μ j1 > Λ₀
    have hcard1 : Sgt.card = 1 := by omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨j1, hj1_eq⟩
    have hμ_le : ∀ j : Fin m, j ≠ j1 → μ j ≤ Λ₀ := by
      intro j hne
      by_contra hgt; push Not at hgt
      have hmem : j ∈ Sgt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
      rw [hj1_eq, Finset.mem_singleton] at hmem
      exact hne hmem
    -- Step 1: μ j1 ≥ 1 from e_0ᵀ W e_0 = 1 and μ_j ≤ Λ₀ < 1 for j ≠ j1
    have hμ1_ge1 : 1 ≤ μ j1 := by
      by_contra hlt; push Not at hlt
      have hsum_lt : quadForm W e0 < 1 := by
        rw [hquad e0]
        have hlt_all : ∀ j : Fin m, μ j < 1 := by
          intro j; by_cases hj : j = j1
          · subst hj; exact hlt
          · exact lt_of_le_of_lt (hμ_le j hj) hΛ_lt
        calc ∑ j : Fin m, μ j * (c j) ^ 2
            < ∑ j : Fin m, 1 * (c j) ^ 2 := by
              refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hlt_all j).le (sq_nonneg _)) ?_
              have hex : ∃ j : Fin m, (c j) ^ 2 > 0 := by
                by_contra hno; push Not at hno
                have hzero : ∑ j : Fin m, (c j) ^ 2 = 0 :=
                  Finset.sum_eq_zero (fun j _ => le_antisymm (hno j) (sq_nonneg _))
                linarith
              rcases hex with ⟨j0, hj0⟩
              exact ⟨j0, Finset.mem_univ j0, mul_lt_mul_of_pos_right (hlt_all j0) hj0⟩
          _ = 1 := by simp [hsum_c2]
      linarith [he0_quad]
    -- Step 2-3: Variance expansion V ≥ c_{j1}^2 (μ_{j1} - 1)^2 + (1 - Λ₀)^2 s^2
    set s2 : ℝ := ∑ j ∈ Finset.univ.erase j1, (c j) ^ 2
    have hc1_s2 : (c j1) ^ 2 + s2 = 1 := by
      dsimp [s2]; rw [Finset.add_sum_erase Finset.univ (fun j => (c j) ^ 2) (Finset.mem_univ j1)]
      exact hsum_c2
    have hV_lb : (c j1) ^ 2 * (μ j1 - 1) ^ 2 + (1 - Λ₀) ^ 2 * s2 ≤ V := by
      have hsplit : ∑ j : Fin m, (μ j - 1) ^ 2 * (c j) ^ 2 =
          (μ j1 - 1) ^ 2 * (c j1) ^ 2 + ∑ j ∈ Finset.univ.erase j1, (μ j - 1) ^ 2 * (c j) ^ 2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j1)).symm
      have htail : (1 - Λ₀) ^ 2 * s2 ≤ ∑ j ∈ Finset.univ.erase j1, (μ j - 1) ^ 2 * (c j) ^ 2 := by
        dsimp [s2]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hne : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have hle := hμ_le j hne
        have hsq : (1 - Λ₀) ^ 2 ≤ (μ j - 1) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have hres_eq := hres e0
      rw [he0_res] at hres_eq
      change degVar G' = ∑ j : Fin m, (μ j - 1) ^ 2 * (c j) ^ 2 at hres_eq
      linarith
    -- Step 4: s2 ≤ smax2, |c j1| ≥ √(1 - smax2) > 0, and μ j1 - Λ₀ ≤ 1 + √V / √(1 - smax2)
    have hs2_le : s2 ≤ smax2 := by
      dsimp [smax2]; rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]
      have h1 : 0 ≤ (c j1) ^ 2 * (μ j1 - 1) ^ 2 := by positivity
      linarith
    have hc1_sq_ge : 1 - smax2 ≤ (c j1) ^ 2 := by linarith
    have hc1_abs_ge : Real.sqrt (1 - smax2) ≤ |c j1| := by
      rw [Real.sqrt_le_left (abs_nonneg _), sq_abs]; exact hc1_sq_ge
    have hμ1_gap : μ j1 - Λ₀ ≤ 1 + Real.sqrt V / Real.sqrt (1 - smax2) := by
      have h1 : (c j1) ^ 2 * (μ j1 - 1) ^ 2 ≤ V := by
        have hs20 : 0 ≤ (1 - Λ₀) ^ 2 * s2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        linarith
      have h2 : |c j1| * (μ j1 - 1) ≤ Real.sqrt V := by
        rw [Real.le_sqrt (mul_nonneg (abs_nonneg _) (by linarith)) hV0, mul_pow, sq_abs]
        exact h1
      have h3 : Real.sqrt (1 - smax2) * (μ j1 - 1) ≤ Real.sqrt V :=
        le_trans (mul_le_mul_of_nonneg_right hc1_abs_ge (by linarith)) h2
      have h4 : μ j1 - 1 ≤ Real.sqrt V / Real.sqrt (1 - smax2) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]; linarith
      linarith
    -- Step 5: For every x ∈ 1_m^⊥, ⟨v j1, x⟩^2 ≤ s2 * ‖x‖^2, hence xᵀ W x ≤ (Λ₀ + (μ1 - Λ₀) s2) ‖x‖^2
    intro x hx_sum
    have hv1_proj : (∑ k : Fin m, v j1 k * x k) ^ 2 ≤ s2 * ∑ k : Fin m, (x k) ^ 2 := by
      -- Subtract c j1 * e0 from v j1: ⟨v j1, x⟩ = ⟨v j1 - c j1 • e0, x⟩ because ⟨e0, x⟩ = 0!
      have he0_x : ∑ k : Fin m, e0 k * x k = 0 := by
        dsimp [e0]; rw [← Finset.mul_sum, hx_sum, mul_zero]
      have hsub_eq : ∑ k : Fin m, v j1 k * x k = ∑ k : Fin m, (v j1 k - c j1 * e0 k) * x k := by
        have : ∀ k, (v j1 k - c j1 * e0 k) * x k = v j1 k * x k - c j1 * (e0 k * x k) := fun k => by ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, he0_x, mul_zero, sub_zero]
      have hnorm_proj : ∑ k : Fin m, (v j1 k - c j1 * e0 k) ^ 2 = s2 := by
        have hexp : ∀ k, (v j1 k - c j1 * e0 k) ^ 2 =
            (v j1 k) ^ 2 - 2 * c j1 * (v j1 k * e0 k) + (c j1) ^ 2 * (e0 k) ^ 2 := fun k => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hv1_norm : ∑ k : Fin m, (v j1 k) ^ 2 = 1 := by
          have := horth j1 j1; simp only [↓reduceIte] at this
          simpa [sq] using this
        have hce : ∑ k : Fin m, v j1 k * e0 k = c j1 := rfl
        rw [hv1_norm, hce, he0_norm]
        linarith
      -- Cauchy-Schwarz: (∑ a_k x_k)^2 ≤ (∑ a_k^2) (∑ x_k^2)
      have hcs : (∑ k : Fin m, (v j1 k - c j1 * e0 k) * x k) ^ 2 ≤
          (∑ k : Fin m, (v j1 k - c j1 * e0 k) ^ 2) * ∑ k : Fin m, (x k) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => v j1 k - c j1 * e0 k) x
      rw [hsub_eq, ← hnorm_proj]; exact hcs
    have hWx : quadForm W x ≤ (Λ₀ + (μ j1 - Λ₀) * s2) * ∑ k : Fin m, (x k) ^ 2 := by
      have hsplit : ∑ j : Fin m, μ j * (∑ k : Fin m, v j k * x k) ^ 2 =
          μ j1 * (∑ k : Fin m, v j1 k * x k) ^ 2 +
          ∑ j ∈ Finset.univ.erase j1, μ j * (∑ k : Fin m, v j k * x k) ^ 2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j1)).symm
      have htail : ∑ j ∈ Finset.univ.erase j1, μ j * (∑ k : Fin m, v j k * x k) ^ 2 ≤
          Λ₀ * ∑ j ∈ Finset.univ.erase j1, (∑ k : Fin m, v j k * x k) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun j hj => ?_)
        exact mul_le_mul_of_nonneg_right (hμ_le j (Finset.mem_erase.mp hj).1) (sq_nonneg _)
      have hpar : (∑ k : Fin m, v j1 k * x k) ^ 2 +
          ∑ j ∈ Finset.univ.erase j1, (∑ k : Fin m, v j k * x k) ^ 2 = ∑ k : Fin m, (x k) ^ 2 := by
        rw [Finset.add_sum_erase Finset.univ (fun j => (∑ k : Fin m, v j k * x k) ^ 2) (Finset.mem_univ j1)]
        exact hparseval x
      have hcomb : quadForm W x ≤ Λ₀ * (∑ k : Fin m, (x k) ^ 2) +
          (μ j1 - Λ₀) * (∑ k : Fin m, v j1 k * x k) ^ 2 := by
        rw [hquad x, hsplit, ← hpar]; linarith
      have hgap0 : 0 ≤ μ j1 - Λ₀ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hv1_proj hgap0
      linarith
    have hcoeff_le : Λ₀ + (μ j1 - Λ₀) * s2 ≤
        Λ₀ + (1 + Real.sqrt V / Real.sqrt (1 - smax2)) * smax2 := by
      have h1 : (μ j1 - Λ₀) * s2 ≤ (1 + Real.sqrt V / Real.sqrt (1 - smax2)) * smax2 :=
        mul_le_mul hμ1_gap hs2_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (by have : 0 ≤ Real.sqrt V / Real.sqrt (1 - smax2) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _); linarith)
      linarith
    have hWx2 : quadForm W x ≤
        (Λ₀ + (1 + Real.sqrt V / Real.sqrt (1 - smax2)) * smax2) * ∑ k : Fin m, (x k) ^ 2 :=
      le_trans hWx (mul_le_mul_of_nonneg_right hcoeff_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    rw [hW_quad, div_le_iff₀ hdbar_pos] at hWx2
    linarith

end Lemma2_5_Perron

/-! ## Section 7: Theorem 2(2) — Classical `λ_2(A) ≤ Λ` (Upgraded `E_{λ_2}` & Exact `F3` Baseline) -/

section Theorem2_2

/-- Upgraded classical `λ_2(A)` density-increment exponent `E_{λ_2}(ε) = 240 (ln(e/ε))^{1/3} / ε`. -/
noncomputable def E_lam2 (ε : ℝ) : ℝ :=
  240 * (L_eps ε) ^ ((1 : ℝ) / 3) / ε

/-- Sparse threshold constant for Theorem 2(2.1) (`M_5` reused at `E_{λ_2}`). -/
noncomputable def n1_lam2 (ε β : ℝ) : ℝ :=
  n1_g3_5 ε β

/-- Numeric Perron-alignment clearance for Theorem 2(2.1):
at `E = E_lam2 ε ≥ 240`, `V = 1.46 / E^{3/2}` and `Λ_0 ≤ (1/960) ε^{3/2} / √L` give
centered spectral cap `≤ κ_max^{(5)}(ε) = (1/480) ε^{3/2} / √L`. -/
lemma lam2_upgraded_perron_numeric {ε Λ₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΛ₀_nonneg : 0 ≤ Λ₀)
    (hΛ₀_le : Λ₀ ≤ ε ^ ((3 : ℝ) / 2) / (960 * Real.sqrt (L_eps ε))) :
    let V := (1.46 : ℝ) / (E_lam2 ε) ^ ((3 : ℝ) / 2)
    let smax2 := V / (1 - Λ₀) ^ 2
    Λ₀ < 1 ∧ smax2 < 1 ∧
    Λ₀ + (1 + Real.sqrt V / Real.sqrt (1 - smax2)) * smax2 ≤ κ_max_g3_5 ε := by
  intro V smax2
  set L : ℝ := L_eps ε
  have hL1 : 1 ≤ L := L_eps_ge_one hε0 hε1
  have hLpos : 0 < L := by linarith
  have hsqL1 : 1 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) hLpos.le, one_pow]; exact hL1
  have hε32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  have hε32_le1 : ε ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  set F : ℝ := ε ^ ((3 : ℝ) / 2) / Real.sqrt L
  have hF_pos : 0 < F := div_pos hε32_pos (Real.sqrt_pos.mpr hLpos)
  have hF_le1 : F ≤ 1 := by dsimp [F]; rw [div_le_one (Real.sqrt_pos.mpr hLpos)]; linarith
  -- Compute E_lam2^(3/2) = 240^(3/2) * √L / ε^(3/2)
  have hE32_eq : (E_lam2 ε) ^ ((3 : ℝ) / 2) = (240 : ℝ) ^ ((3 : ℝ) / 2) / F := by
    unfold E_lam2; dsimp [F]
    rw [Real.div_rpow (by positivity) hε0.le, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hLpos.le _),
        ← Real.rpow_mul hLpos.le, show ((1 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    field_simp [hε32_pos.ne', (Real.sqrt_pos.mpr hLpos).ne']
  have h240_lo : (3718 : ℝ) < (240 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hsq : (15.4919 : ℝ) < Real.sqrt 240 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hV_le : V ≤ 0.000393 * F := by
    dsimp [V]; rw [hE32_eq, div_div_eq_mul_div, mul_comm (1.46 : ℝ), mul_div_assoc]
    have h1 : (1.46 : ℝ) / (240 : ℝ) ^ ((3 : ℝ) / 2) ≤ 0.000393 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact le_trans (mul_le_mul_of_nonneg_left h1 hF_pos.le) (by ring_nf; rfl)
  have hV_num : V ≤ 0.000393 := by nlinarith
  have hΛ₀_F : Λ₀ ≤ (1 / 960 : ℝ) * F := by
    have : ε ^ ((3 : ℝ) / 2) / (960 * Real.sqrt L) = (1 / 960 : ℝ) * F := by dsimp [F]; ring
    linarith
  have hΛ₀_num : Λ₀ ≤ 1 / 960 := by nlinarith
  have h1Λ : (959 / 960 : ℝ) ≤ 1 - Λ₀ := by linarith
  have h1Λ_sq : (0.9979 : ℝ) < (1 - Λ₀) ^ 2 := by nlinarith
  have hsmax2_F : smax2 ≤ 0.000394 * F := by
    dsimp [smax2]; rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith
  have hsmax2_num : smax2 ≤ 0.000394 := by nlinarith
  have hsqV : Real.sqrt V ≤ 0.02 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have hsq1s : (0.999 : ℝ) ≤ Real.sqrt (1 - smax2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hfac : 1 + Real.sqrt V / Real.sqrt (1 - smax2) ≤ 1.021 := by
    have hdiv : Real.sqrt V / Real.sqrt (1 - smax2) ≤ 0.02 / 0.999 :=
      div_le_div₀ (by norm_num) hsqV (by norm_num) hsq1s
    linarith
  have hE_pos : 0 < E_lam2 ε := by unfold E_lam2; positivity
  have htot : Λ₀ + (1 + Real.sqrt V / Real.sqrt (1 - smax2)) * smax2 ≤ (1 / 480 : ℝ) * F := by
    have h1 : (1 + Real.sqrt V / Real.sqrt (1 - smax2)) * smax2 ≤ 1.021 * (0.000394 * F) :=
      mul_le_mul hfac hsmax2_F (div_nonneg (by dsimp [V]; positivity) (sq_nonneg _)) (by norm_num)
    linarith
  have hκ_eq : κ_max_g3_5 ε = (1 / 480 : ℝ) * F := by unfold κ_max_g3_5; dsimp [F]; ring
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Theorem 2(2.1) (Classical `λ_2(A) ≤ Λ` Upgraded Dense Bound — Zero Projector `P_n`).**
For all `ε ∈ (0, 1]`, `d(G) ≥ p > 0`, `m_lb = p^{E_{λ_2}(ε)} n ≥ m_0^{(5)}(ε)`,
`λ_2(A) ≤ Λ ≤ (ε^{3/2} / (960 √L)) (m_lb - 1)`, and `m_lb - 1 ≥ (4610 √L / ε^{5/2}) ln(2n+1)`:
`f^+(G, 1 + ε) > (1/14) √(ε / L) p^{240 L^{1/3} / ε} n`. -/
theorem theorem2_2_1_dense_upgraded {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {ε p Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p) (hΛ0 : 0 ≤ Λ)
    (hlam2 : SecondEigenvalueLe (adjMat G) Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm0 : m0_g3_5 ε ≤ p ^ E_lam2 ε * (n : ℝ))
    (hΛ : Λ ≤ ε ^ ((3 : ℝ) / 2) / (960 * Real.sqrt (L_eps ε)) * (p ^ E_lam2 ε * (n : ℝ) - 1))
    (hround : (4610 * Real.sqrt (L_eps ε) / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) ≤
      p ^ E_lam2 ε * (n : ℝ) - 1) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      (1 / 14 : ℝ) * Real.sqrt (ε / L_eps ε) * p ^ E_lam2 ε * (n : ℝ) < (R.card : ℝ) := by
  have hL1 : 1 ≤ L_eps ε := L_eps_ge_one hε0 hε1
  have hL13 : (1 : ℝ) ≤ (L_eps ε) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hL1 (by norm_num)
  have hE_ge_5 : E_g3_5 ε ≤ E_lam2 ε := by
    unfold E_g3_5 E_lam2; exact div_le_div_of_nonneg_right (by linarith) hε0.le
  have hE_ge_240 : 240 ≤ E_lam2 ε := by
    have : 240 ≤ E_g3_5 ε := by unfold E_g3_5; rw [le_div_iff₀ hε0]; linarith
    linarith
  -- Step 1: Adaptive-Scale DI at E_lam2 ε
  rcases lemma_p3_2_adaptive_density_increment G hn hp0 (by linarith) hdG with
    ⟨U, hU2, hpU, _, hm_ge_mlb, _, hprod_m1, hacU⟩
  have hU_le_n : U.card ≤ n := by have := Finset.card_le_univ U; rwa [Fintype.card_fin] at this
  have hm_ge_m0 : m0_g3_5 ε ≤ (U.card : ℝ) := le_trans hm0 hm_ge_mlb
  have hm_ge_40 : 40 ≤ U.card := by
    have hgt := lt_of_lt_of_le (m0_g3_5_ge_8960 hε0 hε1) hm_ge_m0
    exact_mod_cast (by linarith : (40 : ℝ) ≤ (U.card : ℝ))
  let G' := inducedFinGraph G U
  have hlam2' : SecondEigenvalueLe (adjMat G') Λ := secondEigenvalueLe_inducedFinGraph G Λ hlam2 U
  have hp'_eq : combDensity G' Finset.univ = combDensity G U := combDensity_inducedFinGraph G U
  have hp'_pos : 0 < combDensity G' Finset.univ := by rw [hp'_eq]; linarith
  have hac' : HasAllScaleCap G' Finset.univ (E_lam2 ε) := hasAllScaleCap_inducedFinGraph G hacU
  -- Step 2: Gate 1 Master Degree Variance (Prop 2.4)
  have hvar_raw := prop2_4_master_degree_variance hm_ge_40 G' (by linarith) hp'_pos hac'
  have hC_lt : C_var_cf (E_lam2 ε) < 1.46 := by
    rcases hE_ge_240.eq_or_lt with hEq | hLt
    · rw [← hEq]; exact C_var_cf_240_lt
    · exact lt_trans (C_var_cf_strictAnti (Set.mem_Ici.mpr (by norm_num))
        (Set.mem_Ici.mpr (by linarith)) hLt) C_var_cf_240_lt
  set V : ℝ := 1.46 / (E_lam2 ε) ^ ((3 : ℝ) / 2)
  have hvar : degVar G' ≤ V :=
    le_trans hvar_raw (div_le_div_of_nonneg_right hC_lt.le (Real.rpow_pos_of_pos (by linarith) _).le)
  -- Step 3: Perron Alignment (Lemma 2.5) → CenteredSpectralCap
  set dbar : ℝ := ((U.card : ℝ) - 1) * combDensity G' Finset.univ
  have hdbar_pos : 0 < dbar := by
    have : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU2
    exact mul_pos (by linarith) hp'_pos
  have hΛ₀_le : Λ / dbar ≤ ε ^ ((3 : ℝ) / 2) / (960 * Real.sqrt (L_eps ε)) := by
    rw [div_le_iff₀ hdbar_pos]
    have hdbar_ge : p ^ E_lam2 ε * (n : ℝ) - 1 ≤ dbar := by dsimp [dbar]; rwa [hp'_eq]
    exact le_trans hΛ (mul_le_mul_of_nonneg_left hdbar_ge (by positivity))
  have hnum := lam2_upgraded_perron_numeric hε0 hε1 (div_nonneg hΛ0 hdbar_pos.le) hΛ₀_le
  have hspec_raw := lemma2_5_perron_alignment hU2 G' hΛ0 (by dsimp [V]; positivity) hp'_pos hlam2' hvar
    hnum.1 hnum.2.1
  have hspec' : CenteredSpectralCap (adjMat G') (κ_max_g3_5 ε * dbar) := by
    refine ⟨mul_nonneg (by unfold κ_max_g3_5; positivity) hdbar_pos.le, fun x hx => ?_⟩
    have h1 := hspec_raw.2 x hx
    have h2 : ((Λ / dbar + (1 + Real.sqrt V / Real.sqrt (1 - V / (1 - Λ / dbar) ^ 2)) *
        (V / (1 - Λ / dbar) ^ 2)) * dbar) ≤ κ_max_g3_5 ε * dbar :=
      mul_le_mul_of_nonneg_right hnum.2.2 hdbar_pos.le
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  -- Step 4: Invoke G3-5 Zero-Increment Core directly!
  have hround' : (4610 * Real.sqrt (L_eps ε) / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) ≤ dbar := by
    dsimp [dbar]; rw [hp'_eq]; exact le_trans hround hprod_m1
  rcases theorem_g3_5_zero_increment_core hU_le_n G' hε0 hε1 hE_ge_5 hspec' hm_ge_m0 hp'_pos
      hac' le_rfl hround' with ⟨R', hR'_reg, hR'_pos, hR'_card⟩
  refine ⟨liftSubset U R', isNearlyRegular_liftSubset G U R' (1 + ε) hR'_reg,
    hasPosMinDeg_liftSubset G U R' hR'_pos, ?_⟩
  rw [liftSubset_card]
  have hmul := mul_le_mul_of_nonneg_left hm_ge_mlb
    (by positivity : 0 ≤ (1 / 14 : ℝ) * Real.sqrt (ε / L_eps ε))
  linarith

/-- Helper: pure real numeric inequalities for `theorem2_2_1_sparse_upgraded`. -/
lemma lam2_upgraded_sparse_numeric {n : ℕ} {ε β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hn1 : n1_lam2 ε β ≤ (n : ℝ)) :
    let a : ℝ := 3 * β / (4 * E_lam2 ε)
    let a' : ℝ := β * ε / (360 * (L_eps ε) ^ ((1 : ℝ) / 3))
    let p_0 : ℝ := (n : ℝ) ^ (-a)
    2 ≤ n ∧
    (0 : ℝ) < p_0 ∧
    (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ∧
    m0_g3_5 ε ≤ p_0 ^ E_lam2 ε * (n : ℝ) ∧
    (n : ℝ) ^ (1 - β) ≤
      ε ^ ((3 : ℝ) / 2) / (960 * Real.sqrt (L_eps ε)) * (p_0 ^ E_lam2 ε * (n : ℝ) - 1) ∧
    (4610 * Real.sqrt (L_eps ε) / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) ≤
      p_0 ^ E_lam2 ε * (n : ℝ) - 1 ∧
    (n : ℝ) ^ a' ≤ (1 / 14 : ℝ) * Real.sqrt (ε / L_eps ε) * p_0 ^ E_lam2 ε * (n : ℝ) := by
  intro a a' p_0
  set L : ℝ := L_eps ε
  have hL1 : 1 ≤ L := L_eps_ge_one hε0 hε1
  have hLpos : 0 < L := by linarith
  have hsqL1 : 1 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) hLpos.le, one_pow]; exact hL1
  have hL13_ge1 : 1 ≤ L ^ ((1 : ℝ) / 3) := Real.one_le_rpow hL1 (by norm_num)
  have hεL1 : ε * L ≤ 1 := ε_mul_L_eps_le_one hε0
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
  have h24M5 : 24 * M5 ≤ x := by dsimp [x0] at hx_ge; nlinarith
  have hx_ge_885k : 885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) ≤ x := by
    dsimp [M5, M5_g3_5] at h24M5
    have hnum : 885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) ≤
        24 * (36880 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2))) := by
      rw [show 24 * (36880 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2))) =
        24 * 36880 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hsqL1]) (by positivity)
    linarith only [hnum, h24M5]
  have hx_gt_885k : (885000 : ℝ) < x := by
    have h1 : (885120 : ℝ) ≤ 24 * M5 := by
      have : (885120 : ℝ) = 24 * 36880 := by norm_num
      linarith only [hM5_ge, this]
    linarith only [h1, h24M5]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    by_contra hlt; push Not at hlt
    linarith [Real.rpow_le_one hn_pos.le hlt.le (by positivity : 0 ≤ β / 4)]
  have hx_le_n : x ≤ (n : ℝ) := by
    calc x = (n : ℝ) ^ (β / 4) := rfl
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      _ = (n : ℝ) := Real.rpow_one _
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith only [hx_gt_885k, hx_le_n] : (2 : ℝ) ≤ (n : ℝ))
  have hlog_n : Real.log (n : ℝ) = (4 / β) * Real.log x := by
    dsimp [x]; rw [Real.log_rpow hn_pos]; field_simp
  have hp0_pos : 0 < p_0 := Real.rpow_pos_of_pos hn_pos _
  have hε52_eq : ε ^ ((5 : ℝ) / 2) = ε ^ 2 * Real.sqrt ε := by
    rw [show ((5 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_two, Real.sqrt_eq_rpow]
  have hε32_eq : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_one, Real.sqrt_eq_rpow]
  have hna'_le : (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) := by
    have ha_diff : a - a' = β * ε / (2880 * L ^ ((1 : ℝ) / 3)) := by
      dsimp [a, a', L]; unfold E_lam2; field_simp [(Real.rpow_pos_of_pos hLpos _).ne', hε0.ne']; ring
    have hcase1 : 1 + (n : ℝ) ^ (-(1 - a)) ≤ (n : ℝ) ^ (a - a') := by
      have hlin : 1 + (a - a') * Real.log (n : ℝ) ≤ (n : ℝ) ^ (a - a') := by
        rw [Real.rpow_def_of_pos hn_pos]
        have h1 := Real.add_one_le_exp (Real.log (n : ℝ) * (a - a'))
        have h2 : Real.log (n : ℝ) * (a - a') = (a - a') * Real.log (n : ℝ) := mul_comm _ _
        linarith only [h1, h2]
      have h1a : (1 / 4 : ℝ) ≤ 1 - a := by
        have hE240 : 240 ≤ E_lam2 ε := by
          unfold E_lam2; rw [le_div_iff₀ hε0]; linarith only [hL13_ge1, hε1]
        have ha_le : a ≤ 3 / 960 := by
          dsimp [a]; rw [div_le_iff₀ (by linarith only [hE240])]; linarith only [hβ1, hE240]
        linarith only [ha_le]
      have hlogx_ge : (1 : ℝ) < Real.log x := by
        have hlt : Real.exp 1 < x := by linarith only [exp_one_lt_30_div_11, hx_gt_885k]
        have h := Real.log_lt_log (Real.exp_pos 1) hlt; rwa [Real.log_exp] at h
      have hn1a_ge : x ≤ (n : ℝ) ^ (1 - a) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1, h1a])
      have hprod_gt1 : 1 < (n : ℝ) ^ (1 - a) * ((a - a') * Real.log (n : ℝ)) := by
        rw [ha_diff, hlog_n]
        have hsimp : β * ε / (2880 * L ^ ((1 : ℝ) / 3)) * (4 / β * Real.log x) =
            ε / (720 * L ^ ((1 : ℝ) / 3)) * Real.log x := by
          field_simp [hβ0.ne', (Real.rpow_pos_of_pos hLpos _).ne']; ring
        rw [hsimp]
        have hxε : 885000 ≤ x * (ε / L ^ ((1 : ℝ) / 3)) := by
          have hL13_le : L ^ ((1 : ℝ) / 3) ≤ Real.sqrt L := by
            rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          have h1 : 885000 * L ^ ((1 : ℝ) / 3) / ε ≤ 885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) := by
            rw [div_le_div_iff₀ hε0 (by positivity)]
            have hβε32 : β * ε ^ ((3 : ℝ) / 2) ≤ 1 :=
              mul_le_one₀ hβ1 (Real.rpow_pos_of_pos hε0 _).le (Real.rpow_le_one hε0.le hε1 (by norm_num))
            have hpow : β * ε ^ ((5 : ℝ) / 2) = β * ε ^ ((3 : ℝ) / 2) * ε := by rw [hε52_eq, hε32_eq]; ring
            rw [hpow]
            have hstep1 : L ^ ((1 : ℝ) / 3) * (β * ε ^ ((3 : ℝ) / 2) * ε) ≤ Real.sqrt L * ε := by
              have ha := mul_le_mul_of_nonneg_right hβε32 hε0.le
              have hb := mul_le_mul hL13_le ha (by positivity) (Real.sqrt_pos.mpr hLpos).le
              linarith only [hb]
            linarith only [hstep1]
          have h2 : 885000 * L ^ ((1 : ℝ) / 3) / ε ≤ x := le_trans h1 hx_ge_885k
          have h3 := (div_le_iff₀ hε0).mp h2
          rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]; linarith only [h3]
        have hmul1 : 885000 / 720 ≤ x * (ε / (720 * L ^ ((1 : ℝ) / 3))) := by
          have : x * (ε / (720 * L ^ ((1 : ℝ) / 3))) = (x * (ε / L ^ ((1 : ℝ) / 3))) / 720 := by ring
          linarith only [hxε, this]
        have hmul2 : x * (ε / (720 * L ^ ((1 : ℝ) / 3))) ≤
            (n : ℝ) ^ (1 - a) * (ε / (720 * L ^ ((1 : ℝ) / 3)) * Real.log x) := by
          have hstep1 : x * (ε / (720 * L ^ ((1 : ℝ) / 3))) ≤
              x * (ε / (720 * L ^ ((1 : ℝ) / 3)) * Real.log x) := by
            have hlog1 : ε / (720 * L ^ ((1 : ℝ) / 3)) ≤
                ε / (720 * L ^ ((1 : ℝ) / 3)) * Real.log x := by
              have := mul_le_mul_of_nonneg_left hlogx_ge.le (by positivity : 0 ≤ ε / (720 * L ^ ((1 : ℝ) / 3)))
              linarith only [this]
            exact mul_le_mul_of_nonneg_left hlog1 (by linarith only [hx_gt_885k])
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
  have hE_pos : 0 < E_lam2 ε := by unfold E_lam2; positivity
  have hmlb_eq : p_0 ^ E_lam2 ε * (n : ℝ) = (n : ℝ) ^ (1 - 3 / 4 * β) := by
    dsimp [p_0]; rw [← Real.rpow_mul hn_pos.le]
    have hexp : -a * E_lam2 ε = -(3 / 4 * β) := by dsimp [a]; field_simp [hE_pos.ne']
    rw [hexp]
    conv_lhs => rw [show (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) =
      (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hmlb_ge_x : x ≤ p_0 ^ E_lam2 ε * (n : ℝ) := by
    rw [hmlb_eq]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1])
  have hm0_le : m0_g3_5 ε ≤ p_0 ^ E_lam2 ε * (n : ℝ) := by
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
        have h1 : (ε * L) ^ ((3 : ℝ) / 2) ≤ 1 :=
          Real.rpow_le_one (mul_pos hε0 hLpos).le hεL1 (by norm_num)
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
  have hmlb_m1 : x / 2 ≤ p_0 ^ E_lam2 ε * (n : ℝ) - 1 := by linarith only [hmlb_ge_x, hx_gt_885k]
  have hΛ_ok : (n : ℝ) ^ (1 - β) ≤
      ε ^ ((3 : ℝ) / 2) / (960 * Real.sqrt L) * (p_0 ^ E_lam2 ε * (n : ℝ) - 1) := by
    have h1 : (n : ℝ) ^ (1 - β) * x = p_0 ^ E_lam2 ε * (n : ℝ) := by
      rw [hmlb_eq]; dsimp [x]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h2 : (n : ℝ) ^ (1 - β) ≤ (2 / x) * (p_0 ^ E_lam2 ε * (n : ℝ) - 1) := by
      rw [show (2 / x) * (p_0 ^ E_lam2 ε * (n : ℝ) - 1) =
          (2 * (p_0 ^ E_lam2 ε * (n : ℝ) - 1)) / x by ring, le_div_iff₀ (by linarith only [hx_gt_885k])]
      linarith only [h1, hmlb_m1, hx_gt_885k, hmlb_ge_x]
    have h2x : 2 / x ≤ ε ^ ((3 : ℝ) / 2) / (960 * Real.sqrt L) := by
      rw [div_le_div_iff₀ (by linarith only [hx_gt_885k]) (by positivity)]
      have hprod : 885000 * Real.sqrt L / ε ^ ((3 : ℝ) / 2) ≤ x := by
        have h1 : 885000 * Real.sqrt L / ε ^ ((3 : ℝ) / 2) ≤
            885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hε0 _) (by positivity)]
          have hβε : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1
          have h52 : ε ^ ((5 : ℝ) / 2) = ε * ε ^ ((3 : ℝ) / 2) := by rw [hε52_eq, hε32_eq]; ring
          rw [h52]
          have hfac : 0 < 885000 * Real.sqrt L * ε ^ ((3 : ℝ) / 2) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hβε hfac.le
          have hl : 885000 * Real.sqrt L * (β * (ε * ε ^ ((3 : ℝ) / 2))) =
              (β * ε) * (885000 * Real.sqrt L * ε ^ ((3 : ℝ) / 2)) := by ring
          linarith only [hmul, hl]
        exact le_trans h1 hx_ge_885k
      have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos hε0 ((3 : ℝ) / 2))).mp hprod
      have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
      linarith only [hmul, hsq]
    exact le_trans h2 (mul_le_mul_of_nonneg_right h2x (by linarith only [hmlb_m1, hx_gt_885k]))
  have hround_ok : (4610 * Real.sqrt L / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) ≤
      p_0 ^ E_lam2 ε * (n : ℝ) - 1 := by
    have hinv := claim_x_div_log_3x (by linarith only [hM5_ge] : 1 ≤ M5) hx_ge
    have hM5_log : M5 * Real.log (3 * x) < x :=
      (lt_div_iff₀ (Real.log_pos (by linarith only [hx_gt_885k]))).mp hinv
    have hlog_2n : Real.log (2 * (n : ℝ) + 1) < (4 / β) * Real.log (3 * x) := by
      have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlt1 : Real.log (2 * (n : ℝ) + 1) < Real.log (3 * (n : ℝ)) :=
        Real.log_lt_log (by linarith only [hn2_r]) (by linarith only [hn2_r])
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
  have hbeat : (n : ℝ) ^ a' ≤ (1 / 14 : ℝ) * Real.sqrt (ε / L) * p_0 ^ E_lam2 ε * (n : ℝ) := by
    rw [mul_assoc ((1 / 14 : ℝ) * Real.sqrt (ε / L)), hmlb_eq]
    have ha'_le : a' ≤ 1 / 360 := by
      dsimp [a']
      have hβε : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h360 : 360 ≤ 360 * L ^ ((1 : ℝ) / 3) := by linarith only [hL13_ge1]
      nlinarith only [hβε, h360]
    have hexp_ge : (1 / 8 : ℝ) ≤ 1 - 3 / 4 * β - a' := by linarith only [hβ1, ha'_le]
    have hx_le_n14 : x ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1])
    have hsq_x : Real.sqrt x ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := by
      calc Real.sqrt x ≤ Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt hx_le_n14
        _ = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        _ = (n : ℝ) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge
    have h14_le : 14 * Real.sqrt (L / ε) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) (by linarith only [hx_gt_885k]), mul_pow, Real.sq_sqrt (by positivity)]
      have h196 : 196 * (L / ε) ≤ 885000 * Real.sqrt L / (β * ε ^ ((5 : ℝ) / 2)) := by
        rw [show 196 * (L / ε) = 196 * L / ε by ring, div_le_div_iff₀ hε0 (by positivity)]
        have h2 : ε ^ ((3 : ℝ) / 2) * L ≤ Real.sqrt L := by
          have hsqε : Real.sqrt ε ≤ 1 := by
            calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
              _ = 1 := Real.sqrt_one
          rw [hε32_eq]
          have hstep : ε * Real.sqrt ε * L = (ε * L) * Real.sqrt ε := by ring
          rw [hstep]
          have hprod : (ε * L) * Real.sqrt ε ≤ 1 := mul_le_one₀ hεL1 (Real.sqrt_nonneg _) hsqε
          linarith only [hprod, hsqL1]
        have h52 : ε ^ ((5 : ℝ) / 2) = ε * ε ^ ((3 : ℝ) / 2) := by rw [hε52_eq, hε32_eq]; ring
        rw [h52]
        have hstep1 : L * (β * (ε * ε ^ ((3 : ℝ) / 2))) ≤ Real.sqrt L * ε := by
          have hmul := mul_le_mul_of_nonneg_right h2 hε0.le
          have hβ_mul := mul_le_mul_of_nonneg_right hβ1
            (mul_pos hLpos (mul_pos hε0 (Real.rpow_pos_of_pos hε0 ((3 : ℝ) / 2)))).le
          have hl : L * (β * (ε * ε ^ ((3 : ℝ) / 2))) = β * (L * (ε * ε ^ ((3 : ℝ) / 2))) := by ring
          have hr : L * (ε * ε ^ ((3 : ℝ) / 2)) = ε ^ ((3 : ℝ) / 2) * L * ε := by ring
          linarith only [hmul, hβ_mul, hl, hr]
        have hfac : 0 < Real.sqrt L * ε := mul_pos (Real.sqrt_pos.mpr hLpos) hε0
        linarith only [hstep1, hfac]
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

/-- **Theorem 2(2.1) (Classical `λ_2(A) ≤ n^{1-β}` Upgraded Sparse Unconditional Bound).** -/
theorem theorem2_2_1_sparse_upgraded {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlam2 : SecondEigenvalueLe (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_lam2 ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (β * ε / (360 * (L_eps ε) ^ ((1 : ℝ) / 3))) ≤ (R.card : ℝ) := by
  rcases lam2_upgraded_sparse_numeric hε0 hε1 hβ0 hβ1 hn1 with
    ⟨hn2, hp0_pos, hna'_le, hm0_le, hΛ_ok, hround_ok, hbeat⟩
  set a : ℝ := 3 * β / (4 * E_lam2 ε)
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
    rcases theorem2_2_1_dense_upgraded G hn2 hε0 hε1 hp0_pos (Real.rpow_pos_of_pos hn_pos _).le
        hlam2 hsparse hm0_le hΛ_ok hround_ok with ⟨R, hR_reg, _, hR_card⟩
    exact ⟨R, hR_reg, by linarith only [hR_card, hbeat]⟩

/-- Numeric Perron-alignment clearance for Theorem 2(2.2) (Exact `F3` Baseline):
at `E = C_sp ε > 120.8 / ε`, `V = 1.66 / (120.8 / ε)^{3/2}` and `Λ_0 ≤ (1/680) ε^{3/2}`
yield centered spectral cap `≤ (1/340) ε^{3/2}`. -/
lemma lam2_f3_perron_numeric {ε Λ₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΛ₀_nonneg : 0 ≤ Λ₀) (hΛ₀_le : Λ₀ ≤ (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2)) :
    let V := (1.66 : ℝ) / (120.8 / ε) ^ ((3 : ℝ) / 2)
    let smax2 := V / (1 - Λ₀) ^ 2
    Λ₀ < 1 ∧ smax2 < 1 ∧
    Λ₀ + (1 + Real.sqrt V / Real.sqrt (1 - smax2)) * smax2 ≤ (1 / 340 : ℝ) * ε ^ ((3 : ℝ) / 2) := by
  intro V smax2
  have hε32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  have hε32_le1 : ε ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  have h120_lo : (1327 : ℝ) < (120.8 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hsq : (10.99 : ℝ) < Real.sqrt 120.8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hV_eq : V = (1.66 / (120.8 : ℝ) ^ ((3 : ℝ) / 2)) * ε ^ ((3 : ℝ) / 2) := by
    dsimp [V]; rw [Real.div_rpow (by norm_num) hε0.le, div_div_eq_mul_div]; ring
  have hV_le : V ≤ 0.001251 * ε ^ ((3 : ℝ) / 2) := by
    rw [hV_eq]
    have h1 : (1.66 : ℝ) / (120.8 : ℝ) ^ ((3 : ℝ) / 2) ≤ 0.001251 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_right h1 hε32_pos.le
  have hV_num : V ≤ 0.001251 := by nlinarith
  have hΛ₀_num : Λ₀ ≤ 1 / 680 := by nlinarith
  have h1Λ_sq : (0.997 : ℝ) < (1 - Λ₀) ^ 2 := by nlinarith
  have hsmax2_le : smax2 ≤ 0.001255 * ε ^ ((3 : ℝ) / 2) := by
    dsimp [smax2]; rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith
  have hsmax2_num : smax2 ≤ 0.001255 := by nlinarith
  have hsqV : Real.sqrt V ≤ 0.036 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have hsq1s : (0.999 : ℝ) ≤ Real.sqrt (1 - smax2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hfac : 1 + Real.sqrt V / Real.sqrt (1 - smax2) ≤ 1.037 := by
    have hdiv : Real.sqrt V / Real.sqrt (1 - smax2) ≤ 0.036 / 0.999 :=
      div_le_div₀ (by norm_num) hsqV (by norm_num) hsq1s
    linarith
  have hprod : (1 + Real.sqrt V / Real.sqrt (1 - smax2)) * smax2 ≤
      1.037 * (0.001255 * ε ^ ((3 : ℝ) / 2)) :=
    mul_le_mul hfac hsmax2_le (div_nonneg (by dsimp [V]; positivity) (sq_nonneg _)) (by norm_num)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Theorem 2(2.2) (Classical `λ_2(A) ≤ Λ` Exact `F3` Baseline Dense Bound — Identical `C_sp(ε)`).**
For all `ε ∈ (0, 1]`, `d(G) ≥ p > 0`, `m_lb = p^{C_sp(ε)} n ≥ m_0^{F3}(ε)`,
`λ_2(A) ≤ Λ ≤ (1/680) ε^{3/2} (m_lb - 1)`, and `m_lb - 1 ≥ (3260 / ε^{5/2}) ln(2n+1)`:
`f^+(G, 1 + ε) > (1/10) √ε p^{C_sp(ε)} n`. -/
theorem theorem2_2_2_dense_f3_baseline {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {ε p Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 < p) (hΛ0 : 0 ≤ Λ)
    (hlam2 : SecondEigenvalueLe (adjMat G) Λ)
    (hdG : p ≤ combDensity G Finset.univ)
    (hm0 : m0_F3 ε ≤ p ^ C_sp ε * (n : ℝ))
    (hΛ : Λ ≤ (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) * (p ^ C_sp ε * (n : ℝ) - 1))
    (hround : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      p ^ C_sp ε * (n : ℝ) - 1) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      HasPosMinDeg G R ∧
      (1 / 10 : ℝ) * Real.sqrt ε * p ^ C_sp ε * (n : ℝ) < (R.card : ℝ) := by
  have hC_gt : 120.8 / ε < C_sp ε := (C_sp_bounds hε0 hε1).1
  have h120_ge : (120.8 : ℝ) ≤ 120.8 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hC_gt_120 : (120.8 : ℝ) < C_sp ε := lt_of_le_of_lt h120_ge hC_gt
  rcases lemma_p3_2_adaptive_density_increment G hn hp0 (by linarith) hdG with
    ⟨U, hU2, hpU, _, hm_ge_mlb, _, hprod_m1, hacU⟩
  have hU_le_n : U.card ≤ n := by have := Finset.card_le_univ U; rwa [Fintype.card_fin] at this
  have hm_ge_m0 : m0_F3 ε ≤ (U.card : ℝ) := le_trans hm0 hm_ge_mlb
  have hm_ge_40 : 40 ≤ U.card := by
    have hgt := lt_of_lt_of_le (m0_F3_gt_4462 hε0 hε1) hm_ge_m0
    exact_mod_cast (by linarith : (40 : ℝ) ≤ (U.card : ℝ))
  let G' := inducedFinGraph G U
  have hlam2' : SecondEigenvalueLe (adjMat G') Λ := secondEigenvalueLe_inducedFinGraph G Λ hlam2 U
  have hp'_eq : combDensity G' Finset.univ = combDensity G U := combDensity_inducedFinGraph G U
  have hp'_pos : 0 < combDensity G' Finset.univ := by rw [hp'_eq]; linarith
  have hac' : HasAllScaleCap G' Finset.univ (C_sp ε) := hasAllScaleCap_inducedFinGraph G hacU
  -- Gate 1 Master Variance at C_sp ε > 120.8 / ε ≥ 120.8
  have hvar_raw := prop2_4_master_degree_variance hm_ge_40 G' (by linarith) hp'_pos hac'
  have hC_lt : C_var_cf (C_sp ε) < 1.66 :=
    lt_trans (C_var_cf_strictAnti (Set.mem_Ici.mpr (by norm_num))
      (Set.mem_Ici.mpr (by linarith)) hC_gt_120) C_var_cf_120_8_lt
  set V : ℝ := 1.66 / (120.8 / ε) ^ ((3 : ℝ) / 2)
  have hvar : degVar G' ≤ V := by
    have hden_le : (120.8 / ε) ^ ((3 : ℝ) / 2) ≤ (C_sp ε) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hC_gt.le (by norm_num)
    have hstep := div_le_div₀ (by norm_num) hC_lt.le (Real.rpow_pos_of_pos (by positivity) _) hden_le
    exact le_trans hvar_raw hstep
  -- Lemma 2.5 Perron Alignment → CenteredSpectralCap at (1/340) ε^{3/2} d̄
  set dbar : ℝ := ((U.card : ℝ) - 1) * combDensity G' Finset.univ
  have hdbar_pos : 0 < dbar := by
    have : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU2
    exact mul_pos (by linarith) hp'_pos
  have hΛ₀_le : Λ / dbar ≤ (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) := by
    rw [div_le_iff₀ hdbar_pos]
    have hdbar_ge : p ^ C_sp ε * (n : ℝ) - 1 ≤ dbar := by dsimp [dbar]; rwa [hp'_eq]
    exact le_trans hΛ (mul_le_mul_of_nonneg_left hdbar_ge (by positivity))
  have hnum := lam2_f3_perron_numeric hε0 hε1 (div_nonneg hΛ0 hdbar_pos.le) hΛ₀_le
  have hspec_raw := lemma2_5_perron_alignment hU2 G' hΛ0 (by dsimp [V]; positivity) hp'_pos hlam2' hvar
    hnum.1 hnum.2.1
  have hspec' : CenteredSpectralCap (adjMat G') ((1 / 340 : ℝ) * ε ^ ((3 : ℝ) / 2) * dbar) := by
    refine ⟨mul_nonneg (by positivity) hdbar_pos.le, fun x hx => ?_⟩
    have h1 := hspec_raw.2 x hx
    have h2 := mul_le_mul_of_nonneg_right hnum.2.2 hdbar_pos.le
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hround' : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤ dbar := by
    dsimp [dbar]; rw [hp'_eq]; exact le_trans hround hprod_m1
  rcases core_extract_f3_from_all_scale_cap hU_le_n G' hε0 hε1 le_rfl hspec' hm_ge_m0 hp'_pos
      hac' le_rfl hround' with ⟨R', hR'_reg, hR'_pos, hR'_card⟩
  refine ⟨liftSubset U R', isNearlyRegular_liftSubset G U R' (1 + ε) hR'_reg,
    hasPosMinDeg_liftSubset G U R' hR'_pos, ?_⟩
  rw [liftSubset_card]
  have hmul := mul_le_mul_of_nonneg_left hm_ge_mlb
    (by positivity : 0 ≤ (1 / 10 : ℝ) * Real.sqrt ε)
  linarith

/-- Helper: pure real numeric inequalities for `theorem2_2_2_sparse_f3_baseline`. -/
lemma lam2_f3_sparse_numeric {n : ℕ} {ε β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hn1 : n1_F3 ε β ≤ (n : ℝ)) :
    let a : ℝ := 3 * β / (4 * C_sp ε)
    let a' : ℝ := a_prime_F3 ε β
    let p_0 : ℝ := (n : ℝ) ^ (-a)
    2 ≤ n ∧
    (0 : ℝ) < p_0 ∧
    (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) ∧
    m0_F3 ε ≤ p_0 ^ C_sp ε * (n : ℝ) ∧
    (n : ℝ) ^ (1 - β) ≤ (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) * (p_0 ^ C_sp ε * (n : ℝ) - 1) ∧
    3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤ p_0 ^ C_sp ε * (n : ℝ) - 1 ∧
    (n : ℝ) ^ a' ≤ (1 / 10 : ℝ) * Real.sqrt ε * p_0 ^ C_sp ε * (n : ℝ) := by
  intro a a' p_0
  set M : ℝ := 26080 / (β * ε ^ ((5 : ℝ) / 2))
  have hε52_le1 : ε ^ ((5 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  have hβε52_le1 : β * ε ^ ((5 : ℝ) / 2) ≤ 1 := mul_le_one₀ hβ1 (by positivity) hε52_le1
  have hM_ge : (26080 : ℝ) ≤ M := by
    dsimp [M]; rw [le_div_iff₀ (by positivity)]; linarith
  have h6M_eq : 6 * M = 156480 / (β * ε ^ ((5 : ℝ) / 2)) := by dsimp [M]; ring
  have h2M_eq : 2 * M = 52160 / (β * ε ^ ((5 : ℝ) / 2)) := by dsimp [M]; ring
  have hlog6M_ge : (11.5 : ℝ) < Real.log (6 * M) := by
    have h1 : (156480 : ℝ) ≤ 6 * M := by rw [h6M_eq, le_div_iff₀ (by positivity)]; linarith
    have h2 := Real.log_le_log (by norm_num) h1
    have h3 : (11.5 : ℝ) < Real.log 156480 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have hsq : Real.exp (11.5 : ℝ) ^ 2 < 156480 ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (11.5 : ℝ) = 23 by norm_num]
        have he23 : Real.exp 23 = Real.exp 1 ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he23]
        have ha : Real.exp 1 ^ 23 < (30 / 11 : ℝ) ^ 23 :=
          pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
        have hb : (30 / 11 : ℝ) ^ 23 < (156480 : ℝ) ^ 2 := by norm_num
        linarith
      nlinarith [Real.exp_pos (11.5 : ℝ)]
    linarith
  set x0 : ℝ := 2 * M * Real.log (6 * M)
  have hx0_pos : 0 < x0 := by dsimp [x0]; positivity
  set x : ℝ := (n : ℝ) ^ (β / 4)
  have hn1_eq : n1_F3 ε β = x0 ^ (4 / β) := by
    unfold n1_F3; dsimp [x0]; rw [h2M_eq, h6M_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by rw [hn1_eq]; exact Real.rpow_pos_of_pos hx0_pos _) hn1
  have hx_ge : x0 ≤ x := by
    dsimp [x]
    have h1 := Real.rpow_le_rpow (by rw [hn1_eq]; exact (Real.rpow_pos_of_pos hx0_pos _).le) hn1 (by positivity : 0 ≤ β / 4)
    rw [hn1_eq, ← Real.rpow_mul hx0_pos.le, show 4 / β * (β / 4) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have h23M : 23 * M ≤ x := by dsimp [x0] at hx_ge; nlinarith
  have hx_ge_600k : 599000 / (β * ε ^ ((5 : ℝ) / 2)) ≤ x := by
    dsimp [M] at h23M
    have hnum : 599000 / (β * ε ^ ((5 : ℝ) / 2)) ≤ 23 * (26080 / (β * ε ^ ((5 : ℝ) / 2))) := by
      rw [show 23 * (26080 / (β * ε ^ ((5 : ℝ) / 2))) = 599840 / (β * ε ^ ((5 : ℝ) / 2)) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hnum, h23M]
  have hx_gt_599k : (599000 : ℝ) < x := by
    have h1 : (599840 : ℝ) ≤ 23 * M := by
      have : (599840 : ℝ) = 23 * 26080 := by norm_num
      linarith only [hM_ge, this]
    linarith only [h1, h23M]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    by_contra hlt; push Not at hlt
    linarith [Real.rpow_le_one hn_pos.le hlt.le (by positivity : 0 ≤ β / 4)]
  have hx_le_n : x ≤ (n : ℝ) := by
    calc x = (n : ℝ) ^ (β / 4) := rfl
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      _ = (n : ℝ) := Real.rpow_one _
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith only [hx_gt_599k, hx_le_n] : (2 : ℝ) ≤ (n : ℝ))
  have hlog_n : Real.log (n : ℝ) = (4 / β) * Real.log x := by
    dsimp [x]; rw [Real.log_rpow hn_pos]; field_simp
  have hC := C_sp_bounds hε0 hε1
  have hC_gt_120 : 120.8 < C_sp ε := by
    have : (120.8 : ℝ) ≤ 120.8 / ε := by rw [le_div_iff₀ hε0]; linarith
    linarith only [this, hC.1]
  have hC_pos : 0 < C_sp ε := by linarith only [hC_gt_120]
  have hp0_pos : 0 < p_0 := Real.rpow_pos_of_pos hn_pos _
  have hε52_eq : ε ^ ((5 : ℝ) / 2) = ε ^ 2 * Real.sqrt ε := by
    rw [show ((5 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_two, Real.sqrt_eq_rpow]
  have hε32_eq : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hε0, Real.rpow_one, Real.sqrt_eq_rpow]
  have hna'_le : (n : ℝ) ^ a' ≤ (n : ℝ) / ((n : ℝ) ^ (1 - a) + 1) := by
    have ha_diff : a - a' = β / (12 * C_sp ε) := by
      dsimp [a, a', a_prime_F3]; field_simp [hC_pos.ne']; ring
    have hcase1 : 1 + (n : ℝ) ^ (-(1 - a)) ≤ (n : ℝ) ^ (a - a') := by
      have hlin : 1 + (a - a') * Real.log (n : ℝ) ≤ (n : ℝ) ^ (a - a') := by
        rw [Real.rpow_def_of_pos hn_pos]
        have h1 := Real.add_one_le_exp (Real.log (n : ℝ) * (a - a'))
        have h2 : Real.log (n : ℝ) * (a - a') = (a - a') * Real.log (n : ℝ) := mul_comm _ _
        linarith only [h1, h2]
      have h1a : (1 / 4 : ℝ) ≤ 1 - a := by
        have ha_le : a ≤ 3 / 480 := by
          dsimp [a]; rw [div_le_iff₀ (by linarith only [hC_gt_120])]; linarith only [hβ1, hC_gt_120]
        linarith only [ha_le]
      have hlogx_ge : (1 : ℝ) < Real.log x := by
        have hlt : Real.exp 1 < x := by linarith only [exp_one_lt_30_div_11, hx_gt_599k]
        have h := Real.log_lt_log (Real.exp_pos 1) hlt; rwa [Real.log_exp] at h
      have hn1a_ge : x ≤ (n : ℝ) ^ (1 - a) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1, h1a])
      have hprod_gt1 : 1 < (n : ℝ) ^ (1 - a) * ((a - a') * Real.log (n : ℝ)) := by
        rw [ha_diff, hlog_n]
        have hsimp : β / (12 * C_sp ε) * (4 / β * Real.log x) = (1 / (3 * C_sp ε)) * Real.log x := by
          field_simp [hβ0.ne', hC_pos.ne']; ring
        rw [hsimp]
        have hC_ub : 3 * C_sp ε < x := by
          have hlog17 : Real.log (17 / Real.sqrt ε) ≤ 17 / Real.sqrt ε := by
            linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 17 / Real.sqrt ε)]
          have hC_le : 3 * C_sp ε ≤ 3 * (44 * (17 / Real.sqrt ε) / ε) := by
            have h1 := hC.2
            have h2 : 44 * Real.log (17 / Real.sqrt ε) / ε ≤ 44 * (17 / Real.sqrt ε) / ε :=
              div_le_div_of_nonneg_right (by linarith only [hlog17]) hε0.le
            linarith only [h1, h2]
          have h2244 : 3 * (44 * (17 / Real.sqrt ε) / ε) = 2244 / ε ^ ((3 : ℝ) / 2) := by
            rw [hε32_eq]; field_simp [hε0.ne', (Real.sqrt_pos.mpr hε0).ne']; ring
          have hlt : 2244 / ε ^ ((3 : ℝ) / 2) < 599000 / (β * ε ^ ((5 : ℝ) / 2)) := by
            rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hε0 _) (by positivity)]
            have hβε : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1
            have h52 : ε ^ ((5 : ℝ) / 2) = ε * ε ^ ((3 : ℝ) / 2) := by rw [hε52_eq, hε32_eq]; ring
            rw [h52]
            have hfac : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
            have h1 : 2244 * (β * (ε * ε ^ ((3 : ℝ) / 2))) = (2244 * (β * ε)) * ε ^ ((3 : ℝ) / 2) := by ring
            rw [h1]
            exact mul_lt_mul_of_pos_right (by linarith only [hβε]) hfac
          linarith only [hC_le, h2244, hlt, hx_ge_600k]
        have hstep1 : 1 < x * (1 / (3 * C_sp ε)) := by
          rw [mul_one_div, one_lt_div (by positivity)]; exact hC_ub
        have hstep2 : x * (1 / (3 * C_sp ε)) ≤ (n : ℝ) ^ (1 - a) * (1 / (3 * C_sp ε) * Real.log x) := by
          have ha : 1 / (3 * C_sp ε) ≤ 1 / (3 * C_sp ε) * Real.log x := by
            have := mul_le_mul_of_nonneg_left hlogx_ge.le (by positivity : 0 ≤ 1 / (3 * C_sp ε))
            linarith only [this]
          exact le_trans (mul_le_mul_of_nonneg_left ha (by linarith only [hx_gt_599k]))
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
  have hmlb_eq : p_0 ^ C_sp ε * (n : ℝ) = (n : ℝ) ^ (1 - 3 / 4 * β) := by
    dsimp [p_0]; rw [← Real.rpow_mul hn_pos.le]
    have hexp : -a * C_sp ε = -(3 / 4 * β) := by dsimp [a]; field_simp [hC_pos.ne']
    rw [hexp]
    conv_lhs => rw [show (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) =
      (n : ℝ) ^ (-(3 / 4 * β)) * (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hmlb_ge_x : x ≤ p_0 ^ C_sp ε * (n : ℝ) := by
    rw [hmlb_eq]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1])
  have hm0_le : m0_F3 ε ≤ p_0 ^ C_sp ε * (n : ℝ) := by
    have hlog : Real.log (175 / ε) ≤ 175 / ε := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 175 / ε)]
    have hm0_ub : m0_F3 ε ≤ 151200 / ε ^ 2 := by
      unfold m0_F3
      have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 864 / ε)
      have h2 : 864 / ε * (175 / ε) = 151200 / ε ^ 2 := by ring
      linarith only [h1, h2]
    have hlt : 151200 / ε ^ 2 ≤ 599000 / (β * ε ^ ((5 : ℝ) / 2)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hε0) (by positivity)]
      have hβsq : β * Real.sqrt ε ≤ 1 := by
        have : Real.sqrt ε ≤ 1 := by
          calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
            _ = 1 := Real.sqrt_one
        exact mul_le_one₀ hβ1 (Real.sqrt_nonneg _) this
      rw [hε52_eq]
      have hl : 151200 * (β * (ε ^ 2 * Real.sqrt ε)) = (151200 * (β * Real.sqrt ε)) * ε ^ 2 := by ring
      rw [hl]
      exact mul_le_mul_of_nonneg_right (by linarith only [hβsq]) (sq_nonneg ε)
    linarith only [hm0_ub, hlt, hx_ge_600k, hmlb_ge_x]
  have hmlb_m1 : x / 2 ≤ p_0 ^ C_sp ε * (n : ℝ) - 1 := by linarith only [hmlb_ge_x, hx_gt_599k]
  have hΛ_ok : (n : ℝ) ^ (1 - β) ≤ (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) * (p_0 ^ C_sp ε * (n : ℝ) - 1) := by
    have h1 : (n : ℝ) ^ (1 - β) * x = p_0 ^ C_sp ε * (n : ℝ) := by
      rw [hmlb_eq]; dsimp [x]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h2 : (n : ℝ) ^ (1 - β) ≤ (2 / x) * (p_0 ^ C_sp ε * (n : ℝ) - 1) := by
      rw [show (2 / x) * (p_0 ^ C_sp ε * (n : ℝ) - 1) =
          (2 * (p_0 ^ C_sp ε * (n : ℝ) - 1)) / x by ring, le_div_iff₀ (by linarith only [hx_gt_599k])]
      linarith only [h1, hmlb_m1, hx_gt_599k, hmlb_ge_x]
    have h2x : 2 / x ≤ (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) := by
      rw [div_le_iff₀ (by linarith only [hx_gt_599k])]
      have h599 : 599000 / ε ^ ((3 : ℝ) / 2) ≤ x := by
        have hlt : 599000 / ε ^ ((3 : ℝ) / 2) ≤ 599000 / (β * ε ^ ((5 : ℝ) / 2)) := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hε0 _) (by positivity)]
          have hβε : β * ε ≤ 1 := mul_le_one₀ hβ1 hε0.le hε1
          have h52 : ε ^ ((5 : ℝ) / 2) = ε * ε ^ ((3 : ℝ) / 2) := by rw [hε52_eq, hε32_eq]; ring
          rw [h52]
          have hl : 599000 * (β * (ε * ε ^ ((3 : ℝ) / 2))) = (599000 * (β * ε)) * ε ^ ((3 : ℝ) / 2) := by ring
          rw [hl]
          exact mul_le_mul_of_nonneg_right (by linarith only [hβε]) (Real.rpow_pos_of_pos hε0 _).le
        exact le_trans hlt hx_ge_600k
      have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos hε0 ((3 : ℝ) / 2))).mp h599
      have hr : (1 / 680 : ℝ) * ε ^ ((3 : ℝ) / 2) * x = (x * ε ^ ((3 : ℝ) / 2)) / 680 := by ring
      linarith only [hmul, hr]
    exact le_trans h2 (mul_le_mul_of_nonneg_right h2x (by linarith only [hmlb_m1, hx_gt_599k]))
  have hround_ok : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * (n : ℝ) + 1) ≤
      p_0 ^ C_sp ε * (n : ℝ) - 1 := by
    have hinv := claim_x_div_log_3x (by linarith only [hM_ge] : 1 ≤ M) hx_ge
    have hM_log : M * Real.log (3 * x) < x :=
      (lt_div_iff₀ (Real.log_pos (by linarith only [hx_gt_599k]))).mp hinv
    have hlog_2n : Real.log (2 * (n : ℝ) + 1) < (4 / β) * Real.log (3 * x) := by
      have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlt1 : Real.log (2 * (n : ℝ) + 1) < Real.log (3 * (n : ℝ)) :=
        Real.log_lt_log (by linarith only [hn2_r]) (by linarith only [hn2_r])
      have hmul3 : Real.log (3 * (n : ℝ)) = Real.log 3 + Real.log (n : ℝ) :=
        Real.log_mul (by norm_num) hn_pos.ne'
      have hmul3x : Real.log (3 * x) = Real.log 3 + Real.log x :=
        Real.log_mul (by norm_num) (by linarith only [hx_gt_599k])
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h4b : (1 : ℝ) < 4 / β := by rw [one_lt_div hβ0]; linarith only [hβ1]
      have h3_lt : Real.log 3 + (4 / β) * Real.log x < (4 / β) * (Real.log 3 + Real.log x) := by
        have := mul_lt_mul_of_pos_right h4b hlog3_pos; linarith only [this]
      rw [hmul3, hlog_n] at hlt1; rw [hmul3x]; linarith only [hlt1, h3_lt]
    have heq : (3260 / ε ^ ((5 : ℝ) / 2)) * ((4 / β) * Real.log (3 * x)) = (M / 2) * Real.log (3 * x) := by
      dsimp [M]; field_simp; ring
    have h1 : (3260 / ε ^ ((5 : ℝ) / 2)) * Real.log (2 * (n : ℝ) + 1) < (M / 2) * Real.log (3 * x) := by
      rw [← heq]; exact mul_lt_mul_of_pos_left hlog_2n (by positivity)
    linarith only [h1, hM_log, hmlb_m1]
  have hbeat : (n : ℝ) ^ a' ≤ (1 / 10 : ℝ) * Real.sqrt ε * p_0 ^ C_sp ε * (n : ℝ) := by
    rw [mul_assoc ((1 / 10 : ℝ) * Real.sqrt ε), hmlb_eq]
    have ha'_le : a' ≤ 2 / 360 := by
      dsimp [a', a_prime_F3]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hβ1, hC_gt_120]
    have hexp_ge : (1 / 8 : ℝ) ≤ 1 - 3 / 4 * β - a' := by linarith only [hβ1, ha'_le]
    have hx_le_n14 : x ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hβ1])
    have hsq_x : Real.sqrt x ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := by
      calc Real.sqrt x ≤ Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt hx_le_n14
        _ = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        _ = (n : ℝ) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ (n : ℝ) ^ (1 - 3 / 4 * β - a') := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge
    have h10_le : 10 / Real.sqrt ε ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) (by linarith only [hx_gt_599k]), div_pow, Real.sq_sqrt hε0.le]
      have h100 : 100 / ε ≤ 599000 / (β * ε ^ ((5 : ℝ) / 2)) := by
        rw [div_le_div_iff₀ hε0 (by positivity)]
        have hβε32 : β * ε ^ ((3 : ℝ) / 2) ≤ 1 :=
          mul_le_one₀ hβ1 (Real.rpow_pos_of_pos hε0 _).le (Real.rpow_le_one hε0.le hε1 (by norm_num))
        have h52 : ε ^ ((5 : ℝ) / 2) = ε * ε ^ ((3 : ℝ) / 2) := by rw [hε52_eq, hε32_eq]; ring
        rw [h52]
        have hl : 100 * (β * (ε * ε ^ ((3 : ℝ) / 2))) = (100 * (β * ε ^ ((3 : ℝ) / 2))) * ε := by ring
        rw [hl]
        exact mul_le_mul_of_nonneg_right (by linarith only [hβε32]) hε0.le
      linarith only [h100, hx_ge_600k]
    have hmul := mul_le_mul_of_nonneg_right (le_trans h10_le hsq_x) (Real.rpow_pos_of_pos hn_pos a').le
    rw [← Real.rpow_add hn_pos, show 1 - 3 / 4 * β - a' + a' = 1 - 3 / 4 * β by ring] at hmul
    have h10_mul := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (1 / 10 : ℝ) * Real.sqrt ε)
    have hlhs : (1 / 10 : ℝ) * Real.sqrt ε * (10 / Real.sqrt ε * (n : ℝ) ^ a') = (n : ℝ) ^ a' := by
      field_simp [(Real.sqrt_pos.mpr hε0).ne']
    linarith only [h10_mul, hlhs]
  exact ⟨hn2, hp0_pos, hna'_le, hm0_le, hΛ_ok, hround_ok, hbeat⟩

/-- **Theorem 2(2.2) (Classical `λ_2(A) ≤ n^{1-β}` Exact `F3` Sparse Dichotomy & Unconditional Bound).**
At `n ≥ n_1^{F3}(ε, β)`, preserves `F3` Theorem 1(b)'s exact exponent `a'(ε, β) = 2 β / (3 C_sp(ε))`
and exact threshold `n_1^{F3}(ε, β)` with ZERO degradation under classical `λ_2(A) ≤ n^{1-β}`. -/
theorem theorem2_2_2_sparse_f3_baseline {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlam2 : SecondEigenvalueLe (adjMat G) ((n : ℝ) ^ (1 - β)))
    (hn1 : n1_F3 ε β ≤ (n : ℝ)) :
    ∃ R : Finset (Fin n),
      IsNearlyRegular G R (1 + ε) ∧
      (n : ℝ) ^ (a_prime_F3 ε β) ≤ (R.card : ℝ) := by
  rcases lam2_f3_sparse_numeric hε0 hε1 hβ0 hβ1 hn1 with
    ⟨hn2, hp0_pos, hna'_le, hm0_le, hΛ_ok, hround_ok, hbeat⟩
  set a : ℝ := 3 * β / (4 * C_sp ε)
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
    rcases theorem2_2_2_dense_f3_baseline G hn2 hε0 hε1 hp0_pos (Real.rpow_pos_of_pos hn_pos _).le
        hlam2 hsparse hm0_le hΛ_ok hround_ok with ⟨R, hR_reg, _, hR_card⟩
    exact ⟨R, hR_reg, by linarith only [hR_card, hbeat]⟩

end Theorem2_2

end M1SpecAKS
