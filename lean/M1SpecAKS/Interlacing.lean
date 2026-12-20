import M1SpecAKS.Defs

/-!
# Hereditary `1⊥`-Subspace Interlacing

Proves exact zero-extension interlacing: `λ_max^⊥(A_U) ≤ λ_max^⊥(A)` and
`CenteredSpectralCap (adjMat (inducedFinGraph G U)) Λ` hereditarily on every
induced subset `U ⊆ Fin n`.
-/

open Finset BigOperators

namespace M1SpecAKS

section Lemma1_1

/-- **Hereditary `1⊥`-Subspace Interlacing (Subset Form).**
If `xᵀ A x ≤ Λ ‖x‖₂²` for all `x ∈ 1_n^⊥`, then for every subset `U ⊆ Fin n` and every
`v : Fin n → ℝ` with `∑ u ∈ U, v u = 0`, we have `∑ u,w ∈ U, v_u A_{uw} v_w ≤ Λ ∑ u ∈ U, v_u²`. -/
theorem lemma1_1_hereditary_interlacing {n : ℕ} (A : Fin n → Fin n → ℝ) (Λ : ℝ)
    (hA : OneSidedSpectralBound A Λ) (U : Finset (Fin n)) (v : Fin n → ℝ)
    (hv_orth : ∑ u ∈ U, v u = 0) :
    (∑ u ∈ U, ∑ w ∈ U, v u * A u w * v w) ≤ Λ * ∑ u ∈ U, (v u) ^ 2 := by
  classical
  let x : Fin n → ℝ := fun i => if i ∈ U then v i else 0
  have hx_orth : ∑ i : Fin n, x i = 0 := by
    have hsum : ∑ i : Fin n, x i = ∑ i ∈ U, v i := by
      rw [← Finset.sum_filter (p := fun i => i ∈ U)]
      simp
    rw [hsum, hv_orth]
  have hx_norm : ∑ i : Fin n, (x i) ^ 2 = ∑ u ∈ U, (v u) ^ 2 := by
    have hsq : ∀ i : Fin n, (x i) ^ 2 = if i ∈ U then (v i) ^ 2 else 0 := by
      intro i; dsimp [x]; split_ifs <;> ring
    simp_rw [hsq]
    rw [← Finset.sum_filter (p := fun i => i ∈ U)]
    simp
  have hx_quad : quadForm A x = ∑ u ∈ U, ∑ w ∈ U, v u * A u w * v w := by
    unfold quadForm
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, x i * A i j * x j) =
          if i ∈ U then ∑ w ∈ U, v i * A i w * v w else 0 := by
      intro i
      by_cases hi : i ∈ U
      · simp only [hi, ↓reduceIte]
        have hterm : ∀ j : Fin n, x i * A i j * x j = if j ∈ U then v i * A i j * v j else 0 := by
          intro j
          dsimp [x]
          by_cases hj : j ∈ U <;> simp [hi, hj]
        simp_rw [hterm]
        rw [← Finset.sum_filter (p := fun j => j ∈ U)]
        simp
      · simp only [hi, ↓reduceIte, x, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner]
    rw [← Finset.sum_filter (p := fun i => i ∈ U)]
    simp
  have hbound := hA x hx_orth
  rw [hx_quad, hx_norm] at hbound
  exact hbound

/-- **Hereditary `1⊥`-Subspace Interlacing (Principal Submatrix Form).** -/
theorem lemma1_1_principal_submatrix {n m : ℕ} (A : Fin n → Fin n → ℝ) (Λ : ℝ)
    (hA : OneSidedSpectralBound A Λ) (e : Fin m ↪ Fin n) :
    OneSidedSpectralBound (fun i j => A (e i) (e j)) Λ := by
  classical
  intro v hv_orth
  let U : Finset (Fin n) := Finset.univ.map e
  let vExt : Fin n → ℝ := fun k =>
    if h : ∃ i : Fin m, e i = k then v (Classical.choose h) else 0
  have hvExt_eval : ∀ i : Fin m, vExt (e i) = v i := by
    intro i
    have hex : ∃ j : Fin m, e j = e i := ⟨i, rfl⟩
    simp only [vExt, dif_pos hex]
    exact congrArg v (e.injective (Classical.choose_spec hex))
  have hU_orth : ∑ u ∈ U, vExt u = 0 := by
    simp only [U, Finset.sum_map, hvExt_eval, hv_orth]
  have hbound := lemma1_1_hereditary_interlacing A Λ hA U vExt hU_orth
  have hquad : (∑ u ∈ U, ∑ w ∈ U, vExt u * A u w * vExt w) =
      quadForm (fun i j => A (e i) (e j)) v := by
    unfold quadForm
    simp only [U, Finset.sum_map, hvExt_eval]
  have hnorm : (∑ u ∈ U, (vExt u) ^ 2) = ∑ i : Fin m, (v i) ^ 2 := by
    simp only [U, Finset.sum_map, hvExt_eval]
  rw [hquad, hnorm] at hbound
  exact hbound

/-- **Hereditary `1⊥`-Subspace Interlacing (Induced Graph Form).**
Centered spectral cap `λ_max(PAP) ≤ Λ` propagates hereditarily to every `inducedFinGraph G U`. -/
theorem lemma1_1_graph_interlacing {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Λ : ℝ) (hG : CenteredSpectralCap (adjMat G) Λ) (U : Finset (Fin n)) :
    CenteredSpectralCap (adjMat (inducedFinGraph G U)) Λ := by
  refine ⟨hG.1, ?_⟩
  have hadj : adjMat (inducedFinGraph G U) = fun i j => adjMat G (embedFin U i) (embedFin U j) := by
    funext i j
    rfl
  rw [hadj]
  exact lemma1_1_principal_submatrix (adjMat G) Λ hG.2 (embedFin U)

end Lemma1_1

end M1SpecAKS
