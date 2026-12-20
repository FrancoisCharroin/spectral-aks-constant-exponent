import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import M1SpecAKS.Defs

/-!
# Unconditional Finite-Space Bernoulli Bridges (Hoeffding Lift & Multiplicative Chernoff Rounding)

Proves BOTH finite-space probabilistic bridges **100% unconditionally** via elementary
finite-sum product weights `bernWeightOn U w R = (∏ i ∈ R, w i) * (∏ i ∈ U \ R, (1 - w i))`
on `U.powerset`, with ZERO custom axioms:
- `bernWeightOn_hoeffding_lower`: Finite-sum Hoeffding lower tail.
- `lemma3_2_bernoulli_cap_general`: General discrete-to-fractional cap lifting from
  discrete scale `γ_0` to fractional scale `β_cap > γ_0` with exact tail `δ_tail`.
- `bernWeightOn_chernoff_lower`, `bernWeightOn_chernoff_upper`: Finite-sum multiplicative Chernoff.
- `lemma3_3_bernoulli_rounding_general`: General self-contained Bernoulli rounding for ANY
  fractional weight `w ∈ [0,1]^m` satisfying `(1 + 11ε/20)` fractional regularity on `{w_i > 0}`.
-/

open Finset BigOperators

namespace M1SpecAKS

section FiniteProductWeights

/-- Master generating-function identity for sums over `U.powerset`:
    `∑ R ∈ U.powerset, (∏ i ∈ R, f i) * (∏ i ∈ U \ R, g i) = ∏ i ∈ U, (f i + g i)`. -/
lemma sum_powerset_prod_mul_prod {α : Type*} [DecidableEq α] (U : Finset α) (f g : α → ℝ) :
    ∑ R ∈ U.powerset, (∏ i ∈ R, f i) * (∏ i ∈ U \ R, g i) = ∏ i ∈ U, (f i + g i) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha]
    · have hdisj_img : ∀ R ∈ s.powerset, a ∉ R := fun R hR h => ha (Finset.mem_powerset.mp hR h)
      have h1 : ∑ R ∈ s.powerset, (∏ i ∈ R, f i) * (∏ i ∈ insert a s \ R, g i) =
          g a * ∑ R ∈ s.powerset, (∏ i ∈ R, f i) * (∏ i ∈ s \ R, g i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun R hR => ?_)
        have haR : a ∉ R := hdisj_img R hR
        have hsdiff : insert a s \ R = insert a (s \ R) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxs, hxR⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxs, hxR⟩
          · rintro (rfl | ⟨hxs, hxR⟩)
            · exact ⟨Or.inl rfl, haR⟩
            · exact ⟨Or.inr hxs, hxR⟩
        have ha_sdiff : a ∉ s \ R := fun h => ha (Finset.mem_sdiff.mp h).1
        rw [hsdiff, Finset.prod_insert ha_sdiff]; ring
      have h2 : ∑ R ∈ s.powerset.image (insert a), (∏ i ∈ R, f i) * (∏ i ∈ insert a s \ R, g i) =
          f a * ∑ R ∈ s.powerset, (∏ i ∈ R, f i) * (∏ i ∈ s \ R, g i) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl (fun R hR => ?_)
          have haR : a ∉ R := hdisj_img R hR
          have hsdiff : insert a s \ insert a R = s \ R := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxs, hnot⟩
              · exact False.elim (hnot (Or.inl rfl))
              · exact ⟨hxs, fun hxR => hnot (Or.inr hxR)⟩
            · rintro ⟨hxs, hxR⟩
              refine ⟨Or.inr hxs, ?_⟩
              rintro (rfl | hxR')
              · exact ha hxs
              · exact hxR hxR'
          rw [Finset.prod_insert haR, hsdiff]; ring
        · intro R₁ hR₁ R₂ hR₂ heq
          have ha₁ : a ∉ R₁ := hdisj_img R₁ hR₁
          have ha₂ : a ∉ R₂ := hdisj_img R₂ hR₂
          have h := congrArg (fun T => T.erase a) heq
          rwa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] at h
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro R hR hImg
      rcases Finset.mem_image.mp hImg with ⟨R', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hR (Finset.mem_insert_self a R'))

/-- Explicit finite Bernoulli product weight `μ_U(R) = (∏_{i ∈ R} w_i) (∏_{i ∈ U \ R} (1 - w_i))`. -/
def bernWeightOn {α : Type*} [DecidableEq α] (U : Finset α) (w : α → ℝ) (R : Finset α) : ℝ :=
  (∏ i ∈ R, w i) * (∏ i ∈ U \ R, (1 - w i))

lemma bernWeightOn_nonneg {α : Type*} [DecidableEq α] {U : Finset α} {w : α → ℝ}
    (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) {R : Finset α} (hR : R ∈ U.powerset) :
    0 ≤ bernWeightOn U w R := by
  have hRU : R ⊆ U := Finset.mem_powerset.mp hR
  refine mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg (fun i hi => (hw i (hRU hi)).1)
  · exact Finset.prod_nonneg (fun i hi => by linarith [(hw i (Finset.mem_sdiff.mp hi).1).2])

lemma sum_bernWeightOn_eq_one {α : Type*} [DecidableEq α] (U : Finset α) (w : α → ℝ) :
    ∑ R ∈ U.powerset, bernWeightOn U w R = 1 := by
  unfold bernWeightOn
  rw [sum_powerset_prod_mul_prod]
  have : ∀ i ∈ U, w i + (1 - w i) = 1 := fun i _ => by ring
  rw [Finset.prod_congr rfl this, Finset.prod_const_one]

/-- Factoring out `{v ∈ R}` for any `v ∈ U` and any function `Ψ(R.erase v)`. -/
lemma sum_bernWeightOn_filter_mem {α : Type*} [DecidableEq α] (U : Finset α) (w : α → ℝ)
    {v : α} (hv : v ∈ U) (Ψ : Finset α → ℝ) :
    ∑ R ∈ U.powerset.filter (fun R => v ∈ R), bernWeightOn U w R * Ψ (R.erase v) =
      w v * ∑ R' ∈ (U.erase v).powerset, bernWeightOn (U.erase v) w R' * Ψ R' := by
  rw [Finset.mul_sum]
  refine (Finset.sum_bij (fun R' _ => insert v R') ?_ ?_ ?_ ?_).symm
  · intro R' hR'
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_insert_self v R'⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxR'
    · exact hv
    · exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hR' hxR')).2
  · intro R₁ hR₁ R₂ hR₂ heq
    have hv₁ : v ∉ R₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hR₁ h)).1 rfl
    have hv₂ : v ∉ R₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hR₂ h)).1 rfl
    have h := congrArg (fun T => T.erase v) heq
    rwa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] at h
  · intro R hR
    rcases Finset.mem_filter.mp hR with ⟨hRU, hvR⟩
    refine ⟨R.erase v, Finset.mem_powerset.mpr ?_, Finset.insert_erase hvR⟩
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxv, hxR⟩
    exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_powerset.mp hRU hxR⟩
  · intro R' hR'
    have hvR' : v ∉ R' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hR' h)).1 rfl
    have hsdiff : U \ insert v R' = U.erase v \ R' := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    unfold bernWeightOn
    rw [Finset.prod_insert hvR', hsdiff, Finset.erase_insert hvR']
    ring

lemma sum_bernWeightOn_mem {α : Type*} [DecidableEq α] (U : Finset α) (w : α → ℝ)
    {v : α} (hv : v ∈ U) :
    ∑ R ∈ U.powerset.filter (fun R => v ∈ R), bernWeightOn U w R = w v := by
  have h := sum_bernWeightOn_filter_mem U w hv (fun _ => 1)
  simp only [mul_one, sum_bernWeightOn_eq_one] at h
  exact h

lemma sum_bernWeightOn_mem_pair {α : Type*} [DecidableEq α] (U : Finset α) (w : α → ℝ)
    {u v : α} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) :
    ∑ R ∈ U.powerset.filter (fun R => u ∈ R ∧ v ∈ R), bernWeightOn U w R = w u * w v := by
  have h1 : ∑ R ∈ U.powerset.filter (fun R => u ∈ R ∧ v ∈ R), bernWeightOn U w R =
      ∑ R ∈ U.powerset.filter (fun R => v ∈ R),
        bernWeightOn U w R * (fun R' => if u ∈ R' then (1 : ℝ) else 0) (R.erase v) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    by_cases hvR : v ∈ R
    · by_cases huR : u ∈ R
      · simp [hvR, huR, huv]
      · simp [hvR, huR]
    · simp [hvR]
  rw [h1, sum_bernWeightOn_filter_mem U w hv (fun R' => if u ∈ R' then (1 : ℝ) else 0)]
  have h2 : ∑ R' ∈ (U.erase v).powerset,
      bernWeightOn (U.erase v) w R' * (if u ∈ R' then (1 : ℝ) else 0) =
      ∑ R' ∈ (U.erase v).powerset.filter (fun R' => u ∈ R'), bernWeightOn (U.erase v) w R' := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun _ _ => by split_ifs <;> ring)
  rw [h2, sum_bernWeightOn_mem (U.erase v) w (Finset.mem_erase.mpr ⟨huv, hu⟩)]
  ring

/-- Independence of `{v ∈ R}` and any predicate `P (R ∩ T)` when `v ∉ T`. -/
lemma sum_bernWeightOn_indep_event {α : Type*} [DecidableEq α] (U T : Finset α) (w : α → ℝ)
    {v : α} (hv : v ∈ U) (hvT : v ∉ T) (P : Finset α → Prop) [DecidablePred P] :
    ∑ R ∈ U.powerset.filter (fun R => v ∈ R ∧ P (R ∩ T)), bernWeightOn U w R =
      w v * ∑ R' ∈ (U.erase v).powerset.filter (fun R' => P (R' ∩ T)),
        bernWeightOn (U.erase v) w R' := by
  have h1 : ∑ R ∈ U.powerset.filter (fun R => v ∈ R ∧ P (R ∩ T)), bernWeightOn U w R =
      ∑ R ∈ U.powerset.filter (fun R => v ∈ R),
        bernWeightOn U w R * (fun R' => if P (R' ∩ T) then (1 : ℝ) else 0) (R.erase v) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    have hinter : R.erase v ∩ T = R ∩ T := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hxR⟩, hxT⟩; exact ⟨hxR, hxT⟩
      · rintro ⟨hxR, hxT⟩; exact ⟨⟨fun h => hvT (h ▸ hxT), hxR⟩, hxT⟩
    by_cases hvR : v ∈ R
    · by_cases hP : P (R ∩ T)
      · simp [hvR, hinter, hP]
      · simp [hvR, hinter, hP]
    · simp [hvR]
  rw [h1, sum_bernWeightOn_filter_mem U w hv (fun R' => if P (R' ∩ T) then (1 : ℝ) else 0)]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun _ _ => by split_ifs <;> ring)

/-- Subset MGF identity: `∑_{R ⊆ U} μ_U(R) exp(t |R ∩ T|) = ∏_{i ∈ T} (1 - w_i + w_i exp t)`. -/
lemma bernWeightOn_mgf {α : Type*} [DecidableEq α] (U T : Finset α) (hTU : T ⊆ U)
    (w : α → ℝ) (t : ℝ) :
    ∑ R ∈ U.powerset, bernWeightOn U w R * Real.exp (t * ((R ∩ T).card : ℝ)) =
      ∏ i ∈ T, (w i * Real.exp t + (1 - w i)) := by
  let f : α → ℝ := fun i => w i * (if i ∈ T then Real.exp t else 1)
  have hterm : ∀ R ∈ U.powerset,
      bernWeightOn U w R * Real.exp (t * ((R ∩ T).card : ℝ)) =
      (∏ i ∈ R, f i) * (∏ i ∈ U \ R, (1 - w i)) := by
    intro R _
    have hexp : Real.exp (t * ((R ∩ T).card : ℝ)) = ∏ i ∈ R, (if i ∈ T then Real.exp t else 1) := by
      rw [← Finset.prod_filter (p := fun i => i ∈ T)]
      have hfilt : R.filter (fun i => i ∈ T) = R ∩ T := by ext x; simp
      rw [hfilt, Finset.prod_const, ← Real.exp_nat_mul]
      congr 1; ring
    unfold bernWeightOn
    rw [hexp]
    have hprod : (∏ i ∈ R, w i) * (∏ i ∈ R, (if i ∈ T then Real.exp t else 1)) = ∏ i ∈ R, f i := by
      rw [← Finset.prod_mul_distrib]
    calc (∏ i ∈ R, w i) * (∏ i ∈ U \ R, (1 - w i)) * (∏ i ∈ R, (if i ∈ T then Real.exp t else 1))
        = ((∏ i ∈ R, w i) * (∏ i ∈ R, (if i ∈ T then Real.exp t else 1))) *
            (∏ i ∈ U \ R, (1 - w i)) := by ring
      _ = (∏ i ∈ R, f i) * (∏ i ∈ U \ R, (1 - w i)) := by rw [hprod]
  rw [Finset.sum_congr rfl hterm, sum_powerset_prod_mul_prod]
  rw [← Finset.union_sdiff_of_subset hTU, Finset.prod_union Finset.disjoint_sdiff]
  have hT : ∏ i ∈ T, (f i + (1 - w i)) = ∏ i ∈ T, (w i * Real.exp t + (1 - w i)) :=
    Finset.prod_congr rfl (fun i hi => by simp [f, hi])
  have hrest : ∏ i ∈ U \ T, (f i + (1 - w i)) = 1 := by
    have : ∀ i ∈ U \ T, f i + (1 - w i) = 1 := by
      intro i hi
      simp only [f, (Finset.mem_sdiff.mp hi).2, ↓reduceIte]; ring
    rw [Finset.prod_congr rfl this, Finset.prod_const_one]
  rw [hT, hrest, mul_one]

/-- Expectation of `2 e_G(R)` equals `wᵀ A w` (since `A_{uu} = 0`). -/
lemma bernWeightOn_exp_doubleEdgeCount {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (w : Fin m → ℝ) :
    ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset,
      bernWeightOn Finset.univ w R * (doubleEdgeCount G R : ℝ) =
      quadForm (adjMat G) w := by
  classical
  have hrewrite : ∀ R ∈ (Finset.univ : Finset (Fin m)).powerset,
      bernWeightOn Finset.univ w R * (doubleEdgeCount G R : ℝ) =
      ∑ u : Fin m, ∑ v : Fin m,
        if u ∈ R ∧ v ∈ R then bernWeightOn Finset.univ w R * adjMat G u v else 0 := by
    intro R _
    rw [doubleEdgeCount_cast_eq_sum_adjMat, Finset.mul_sum]
    have houter : (∑ u ∈ R, bernWeightOn Finset.univ w R * ∑ v ∈ R, adjMat G u v) =
        ∑ u : Fin m, if u ∈ R then bernWeightOn Finset.univ w R * ∑ v ∈ R, adjMat G u v else 0 := by
      rw [← Finset.sum_filter (p := fun u => u ∈ R)]
      simp
    rw [houter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hu : u ∈ R
    · simp only [hu, ↓reduceIte, true_and, Finset.mul_sum]
      rw [← Finset.sum_filter (p := fun v => v ∈ R)]
      simp
    · simp [hu]
  rw [Finset.sum_congr rfl hrewrite]
  rw [Finset.sum_comm]
  unfold quadForm
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  by_cases huv : u = v
  · subst huv
    simp [adjMat_diag G u]
  · rw [← Finset.sum_filter (p := fun R => u ∈ R ∧ v ∈ R)]
    rw [← Finset.sum_mul, sum_bernWeightOn_mem_pair Finset.univ w (Finset.mem_univ u)
      (Finset.mem_univ v) huv]
    ring

/-- Expectation of `|R|(|R| - 1)` equals `(∑ w_u)^2 - ∑ w_u^2`. -/
lemma bernWeightOn_exp_card_mul_sub_one {m : ℕ} (w : Fin m → ℝ) :
    ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset,
      bernWeightOn Finset.univ w R * ((R.card : ℝ) * ((R.card : ℝ) - 1)) =
      (∑ u : Fin m, w u) ^ 2 - ∑ u : Fin m, (w u) ^ 2 := by
  classical
  have hcard : ∀ R : Finset (Fin m),
      (R.card : ℝ) * ((R.card : ℝ) - 1) =
      ∑ u : Fin m, ∑ v : Fin m, if u ∈ R ∧ v ∈ R ∧ u ≠ v then (1 : ℝ) else 0 := by
    intro R
    have h1 : (∑ u : Fin m, ∑ v : Fin m, if u ∈ R ∧ v ∈ R ∧ u ≠ v then (1 : ℝ) else 0) =
        ∑ u ∈ R, ((R.card : ℝ) - 1) := by
      have houter : ∀ u : Fin m,
          (∑ v : Fin m, if u ∈ R ∧ v ∈ R ∧ u ≠ v then (1 : ℝ) else 0) =
          if u ∈ R then ((R.card : ℝ) - 1) else 0 := by
        intro u
        by_cases hu : u ∈ R
        · simp only [hu, ↓reduceIte, true_and]
          have hfilt : (Finset.univ.filter (fun v : Fin m => v ∈ R ∧ u ≠ v)) = R.erase u := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_comm]
            tauto
          rw [Finset.sum_boole, hfilt, Finset.card_erase_of_mem hu]
          have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨u, hu⟩
          rw [Nat.cast_sub hpos, Nat.cast_one]
        · simp [hu]
      simp_rw [houter]
      rw [← Finset.sum_filter (p := fun u => u ∈ R)]
      simp
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  have hrewrite : ∀ R ∈ (Finset.univ : Finset (Fin m)).powerset,
      bernWeightOn Finset.univ w R * ((R.card : ℝ) * ((R.card : ℝ) - 1)) =
      ∑ u : Fin m, ∑ v : Fin m,
        if u ≠ v then (if u ∈ R ∧ v ∈ R then bernWeightOn Finset.univ w R else 0) else 0 := by
    intro R _
    rw [hcard R, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases huv : u ≠ v <;> by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp [huv, hu, hv]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  have hrhs : (∑ u : Fin m, w u) ^ 2 - ∑ u : Fin m, (w u) ^ 2 =
      ∑ u : Fin m, ∑ v : Fin m, if u ≠ v then w u * w v else 0 := by
    have hsq : (∑ u : Fin m, w u) ^ 2 = ∑ u : Fin m, ∑ v : Fin m, w u * w v := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
    rw [hsq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hdiag : (∑ v : Fin m, if u ≠ v then w u * w v else 0) + (w u) ^ 2 =
        ∑ v : Fin m, w u * w v := by
      have hsplit : ∀ v : Fin m, w u * w v = (if u ≠ v then w u * w v else 0) +
          (if v = u then (w u) ^ 2 else 0) := by
        intro v
        by_cases hvu : v = u
        · subst hvu; simp [sq]
        · simp [Ne.symm hvu, hvu]
      rw [Finset.sum_congr rfl (fun v _ => hsplit v), Finset.sum_add_distrib]
      simp
    linarith
  rw [hrhs]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  by_cases huv : u ≠ v
  · rw [if_pos huv]
    simp_rw [if_pos huv]
    rw [← Finset.sum_filter (p := fun R => u ∈ R ∧ v ∈ R)]
    exact sum_bernWeightOn_mem_pair Finset.univ w (Finset.mem_univ u) (Finset.mem_univ v) huv
  · rw [if_neg huv]
    refine Finset.sum_eq_zero (fun _ _ => if_neg huv)

end FiniteProductWeights

section HoeffdingAndChernoff

/-- **Hoeffding's Lemma for Bernoulli(p):** `(1 - p) + p exp(t) ≤ exp(p t + t^2 / 8)`. -/
lemma hoeffding_bernoulli_mgf {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) + p * Real.exp t ≤ Real.exp (p * t + t ^ 2 / 8) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp only [sub_zero, zero_mul, add_zero]
    exact Real.one_le_exp (by positivity)
  rcases hp1.eq_or_lt with rfl | hp_lt1
  · simp only [sub_self, zero_add, one_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  let u : ℝ → ℝ := fun x => 1 - p + p * Real.exp x
  have hu_pos : ∀ x, 0 < u x := fun x => by dsimp [u]; positivity
  let h : ℝ → ℝ := fun x => Real.log (u x) - p * x - x ^ 2 / 8
  let g : ℝ → ℝ := fun x => p * Real.exp x / u x - p - x / 4
  have hu_deriv : ∀ x, HasDerivAt u (p * Real.exp x) x := fun x => by
    have h1 := ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
    simpa [u] using h1
  have hh_deriv : ∀ x, HasDerivAt h (g x) x := fun x => by
    have h1 : HasDerivAt (fun y => Real.log (u y)) (p * Real.exp x / u x) x :=
      (hu_deriv x).log (hu_pos x).ne'
    have h2 : HasDerivAt (fun y => p * y) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h3 : HasDerivAt (fun y => y ^ 2 / 8) (x / 4) x := by
      refine ((hasDerivAt_pow 2 x).div_const 8).congr_deriv ?_
      push_cast; ring
    exact (h1.sub h2).sub h3
  have hg_deriv : ∀ x, HasDerivAt g (p * Real.exp x * (1 - p) / (u x) ^ 2 - 1 / 4) x := fun x => by
    have hnum : HasDerivAt (fun y => p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hq : HasDerivAt (fun y => p * Real.exp y / u y)
        ((p * Real.exp x * u x - p * Real.exp x * (p * Real.exp x)) / (u x) ^ 2) x :=
      hnum.div (hu_deriv x) (hu_pos x).ne'
    have hq' : HasDerivAt (fun y => p * Real.exp y / u y)
        (p * Real.exp x * (1 - p) / (u x) ^ 2) x := by
      convert hq using 1; dsimp [u]; ring
    have hlin : HasDerivAt (fun y => y / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    exact (hq'.sub_const p).sub hlin
  have hg_anti : Antitone g := by
    refine antitone_of_deriv_nonpos (fun x => (hg_deriv x).differentiableAt) (fun x => ?_)
    rw [(hg_deriv x).deriv]
    have hsq_pos : 0 < (u x) ^ 2 := sq_pos_of_pos (hu_pos x)
    have hle : p * Real.exp x * (1 - p) / (u x) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hsq_pos]
      dsimp [u]
      nlinarith [sq_nonneg (p * Real.exp x - (1 - p))]
    linarith
  have hg0 : g 0 = 0 := by simp [g, u]
  have hh0 : h 0 = 0 := by simp [h, u]
  have hht_nonpos : h t ≤ 0 := by
    rcases le_total 0 t with ht0 | ht0
    · have hanti : AntitoneOn h (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hh_deriv x).deriv]
            have hx0 : (0 : ℝ) ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
            linarith [hg_anti hx0, hg0])
      have := hanti (Set.mem_Ici.mpr (le_refl 0)) ht0 ht0
      linarith [hh0]
    · have hmono : MonotoneOn h (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hh_deriv x).deriv]
            have hx0 : x ≤ (0 : ℝ) := le_of_lt (by simpa [interior_Iic] using hx)
            linarith [hg_anti hx0, hg0])
      have := hmono ht0 (Set.mem_Iic.mpr (le_refl 0)) ht0
      linarith [hh0]
  have hlog : Real.log (u t) ≤ p * t + t ^ 2 / 8 := by dsimp [h] at hht_nonpos; linarith
  calc (1 - p) + p * Real.exp t = Real.exp (Real.log (u t)) := (Real.exp_log (hu_pos t)).symm
    _ ≤ Real.exp (p * t + t ^ 2 / 8) := Real.exp_le_exp.mpr hlog

/-- **Finite-Sum Hoeffding Lower Tail (Unconditionally Proved).** -/
theorem bernWeightOn_hoeffding_lower {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1)
    (γ γ_0 : ℝ) (hsum : ∑ i : Fin m, w i = γ * (m : ℝ)) (hγ : γ_0 ≤ γ) :
    ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun R => (R.card : ℝ) < γ_0 * (m : ℝ)),
      bernWeightOn Finset.univ w R ≤
      Real.exp (-2 * (γ - γ_0) ^ 2 * (m : ℝ)) := by
  classical
  set t : ℝ := -4 * (γ - γ_0)
  have ht_nonpos : t ≤ 0 := by dsimp [t]; linarith
  have hmarkov :
      ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun R => (R.card : ℝ) < γ_0 * (m : ℝ)),
        bernWeightOn Finset.univ w R ≤
      Real.exp (-t * (γ_0 * (m : ℝ))) *
        ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset,
          bernWeightOn Finset.univ w R * Real.exp (t * ((R ∩ Finset.univ).card : ℝ)) := by
    rw [Finset.mul_sum]
    calc ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun R => (R.card : ℝ) < γ_0 * (m : ℝ)),
            bernWeightOn Finset.univ w R
        ≤ ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun R => (R.card : ℝ) < γ_0 * (m : ℝ)),
            Real.exp (-t * (γ_0 * (m : ℝ))) *
              (bernWeightOn Finset.univ w R * Real.exp (t * ((R ∩ Finset.univ).card : ℝ))) := by
          refine Finset.sum_le_sum (fun R hR => ?_)
          rcases Finset.mem_filter.mp hR with ⟨hRp, hlt⟩
          have hμ : 0 ≤ bernWeightOn Finset.univ w R :=
            bernWeightOn_nonneg (fun i _ => hw i) hRp
          have hge1 : 1 ≤ Real.exp (-t * (γ_0 * (m : ℝ))) *
              Real.exp (t * ((R ∩ Finset.univ).card : ℝ)) := by
            rw [← Real.exp_add, Finset.inter_univ]
            refine Real.one_le_exp ?_
            have : -t * (γ_0 * (m : ℝ)) + t * (R.card : ℝ) = (-t) * (γ_0 * (m : ℝ) - (R.card : ℝ)) := by
              ring
            rw [this]
            exact mul_nonneg (by linarith) (by linarith)
          nlinarith
      _ ≤ ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset,
            Real.exp (-t * (γ_0 * (m : ℝ))) *
              (bernWeightOn Finset.univ w R * Real.exp (t * ((R ∩ Finset.univ).card : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun R hR _ => ?_)
          have hμ := bernWeightOn_nonneg (fun i _ => hw i) hR
          positivity
  rw [bernWeightOn_mgf Finset.univ Finset.univ (Finset.Subset.refl _) w t] at hmarkov
  have hprod : ∏ i : Fin m, (w i * Real.exp t + (1 - w i)) ≤
      ∏ i : Fin m, Real.exp (w i * t + t ^ 2 / 8) := by
    refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
    · have h1 := (hw i).1; have h2 := (hw i).2; positivity
    · have h := hoeffding_bernoulli_mgf (hw i).1 (hw i).2 (t := t)
      linarith
  have hprod_eq : ∏ i : Fin m, Real.exp (w i * t + t ^ 2 / 8) =
      Real.exp (γ * (m : ℝ) * t + (m : ℝ) * (t ^ 2 / 8)) := by
    rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun R => (R.card : ℝ) < γ_0 * (m : ℝ)),
          bernWeightOn Finset.univ w R
      ≤ Real.exp (-t * (γ_0 * (m : ℝ))) * ∏ i : Fin m, (w i * Real.exp t + (1 - w i)) := hmarkov
    _ ≤ Real.exp (-t * (γ_0 * (m : ℝ))) * Real.exp (γ * (m : ℝ) * t + (m : ℝ) * (t ^ 2 / 8)) := by
        rw [← hprod_eq]
        exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-2 * (γ - γ_0) ^ 2 * (m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp [t]; ring

/-- Lower Chernoff rate inequality: `(1 - x) ln(1 - x) + x ≥ x^2 / 2` for `x ∈ [0, 1)`. -/
lemma chernoff_lower_phi {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ^ 2 / 2 ≤ (1 - x) * Real.log (1 - x) + x := by
  let f : ℝ → ℝ := fun t => (1 - t) * Real.log (1 - t) + t - t ^ 2 / 2
  have hf_deriv : ∀ t < (1 : ℝ), HasDerivAt f (-Real.log (1 - t) - t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith
    have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) t :=
      (hasDerivAt_id t).const_sub 1
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - t)) t :=
      hsub.log h1t.ne'
    have hmul : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y))
        (-1 * Real.log (1 - t) + (1 - t) * (-1 / (1 - t))) t :=
      hsub.fun_mul hlog
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
      push_cast; ring
    have htot : HasDerivAt f
        (-1 * Real.log (1 - t) + (1 - t) * (-1 / (1 - t)) + 1 - t) t :=
      (hmul.fun_add (hasDerivAt_id t)).fun_sub hsq
    refine htot.congr_deriv ?_
    have hcancel : (1 - t) * (-1 / (1 - t)) = -1 := by
      rw [mul_div_cancel₀ _ h1t.ne']
    linarith
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro t ht
      exact (hf_deriv t ht.2).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using ht
      exact (hf_deriv t ht'.2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using ht
      rw [(hf_deriv t ht'.2).deriv]
      have hlog_le : Real.log (1 - t) ≤ (1 - t) - 1 :=
        Real.log_le_sub_one_of_pos (by linarith [ht'.2])
      linarith
  have h0 := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨hx0, hx1⟩ hx0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp [f] at h0
  linarith

/-- Upper Chernoff rate inequality: `(1 + x) ln(1 + x) - x ≥ x^2 / 3` for `x ∈ [0, 1]`. -/
lemma chernoff_upper_phi {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 / 3 ≤ (1 + x) * Real.log (1 + x) - x := by
  let f : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t - t ^ 2 / 3
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (2 / 3 : ℝ) * t
  have hf_deriv : ∀ t > (-1 : ℝ), HasDerivAt f (g t) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 t :=
      (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t :=
      hadd.log h1t.ne'
    have hmul : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t :=
      hadd.fun_mul hlog
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 3) ((2 / 3 : ℝ) * t) t := by
      refine ((hasDerivAt_pow 2 t).div_const 3).congr_deriv ?_
      push_cast; ring
    have htot : HasDerivAt f
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t)) - 1 - (2 / 3 : ℝ) * t) t :=
      (hmul.fun_sub (hasDerivAt_id t)).fun_sub hsq
    refine htot.congr_deriv ?_
    have hcancel : (1 + t) * (1 / (1 + t)) = 1 := by
      rw [mul_div_cancel₀ _ h1t.ne']
    dsimp [g]; linarith
  have hg_deriv : ∀ t > (-1 : ℝ), HasDerivAt g (1 / (1 + t) - 2 / 3) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 t :=
      (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t :=
      hadd.log h1t.ne'
    have hlin : HasDerivAt (fun y : ℝ => (2 / 3 : ℝ) * y) (2 / 3) t := by
      simpa using (hasDerivAt_id t).const_mul (2 / 3 : ℝ)
    exact hlog.sub hlin
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have he2 : Real.exp (2 / 3 : ℝ) ^ 3 < 2 ^ 3 := by
      rw [← Real.exp_nat_mul]
      have h3 : (3 : ℕ) * (2 / 3 : ℝ) = 2 := by norm_num
      rw [h3]
      have he1 := Real.exp_one_lt_d9
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hexp2]
      nlinarith [Real.exp_pos 1]
    nlinarith [Real.exp_pos (2 / 3 : ℝ), sq_nonneg (Real.exp (2 / 3 : ℝ) - 2)]
  have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t := by
    intro t ht
    rcases le_total t (1 / 2) with ht_lo | ht_hi
    · have hmono_g : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (fun y hy => (hg_deriv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
          (fun y hy => (hg_deriv y (by
            have hy' : y ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hy
            linarith [hy'.1])).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            have hy' : y ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hy
            rw [(hg_deriv y (by linarith [hy'.1])).deriv]
            have : (2 / 3 : ℝ) ≤ 1 / (1 + y) := by
              rw [le_div_iff₀ (by linarith [hy'.1])]; linarith [hy'.2]
            linarith)
      have hg0 : g 0 = 0 := by simp [g]
      have := hmono_g (Set.left_mem_Icc.mpr (by norm_num)) ⟨ht.1, ht_lo⟩ ht.1
      linarith [hg0]
    · have hanti_g : AntitoneOn g (Set.Icc (1 / 2) 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1)
          (fun y hy => (hg_deriv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
          (fun y hy => (hg_deriv y (by
            have hy' : y ∈ Set.Ioo (1 / 2 : ℝ) 1 := by simpa [interior_Icc] using hy
            linarith [hy'.1])).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            have hy' : y ∈ Set.Ioo (1 / 2 : ℝ) 1 := by simpa [interior_Icc] using hy
            rw [(hg_deriv y (by linarith [hy'.1])).deriv]
            have : 1 / (1 + y) ≤ (2 / 3 : ℝ) := by
              rw [div_le_iff₀ (by linarith [hy'.1])]; linarith [hy'.1]
            linarith)
      have hg1 : 0 < g 1 := by
        dsimp [g]; norm_num; linarith [hlog2]
      have := hanti_g ⟨ht_hi, ht.2⟩ (Set.right_mem_Icc.mpr (by norm_num)) ht.2
      linarith
  have hmono_f : MonotoneOn f (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun y hy => (hf_deriv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (fun y hy => (hf_deriv y (by
        have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hy
        linarith [hy'.1])).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hy
        rw [(hf_deriv y (by linarith [hy'.1])).deriv]
        exact hg_nonneg y ⟨hy'.1.le, hy'.2.le⟩)
  have hf0 : f 0 = 0 := by simp [f]
  have h0 := hmono_f (Set.left_mem_Icc.mpr zero_le_one) ⟨hx0, hx1⟩ hx0
  rw [hf0] at h0
  dsimp [f] at h0
  linarith

/-- **Finite-Sum Multiplicative Chernoff Lower Tail (Unconditionally Proved).** -/
theorem bernWeightOn_chernoff_lower {α : Type*} [DecidableEq α]
    (U T : Finset α) (hTU : T ⊆ U) (w : α → ℝ) (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let μ : ℝ := ∑ i ∈ T, w i
    ∑ R ∈ U.powerset.filter (fun R => ((R ∩ T).card : ℝ) ≤ (1 - δ) * μ),
      bernWeightOn U w R ≤ Real.exp (-(δ ^ 2 / 2) * μ) := by
  classical
  intro μ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg (fun i hi => (hw i (hTU hi)).1)
  set t : ℝ := Real.log (1 - δ)
  have ht_nonpos : t ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hmarkov :
      ∑ R ∈ U.powerset.filter (fun R => ((R ∩ T).card : ℝ) ≤ (1 - δ) * μ),
        bernWeightOn U w R ≤
      Real.exp (-t * ((1 - δ) * μ)) *
        ∑ R ∈ U.powerset, bernWeightOn U w R * Real.exp (t * ((R ∩ T).card : ℝ)) := by
    conv_rhs => rw [Finset.mul_sum]
    calc ∑ R ∈ U.powerset.filter (fun R => ((R ∩ T).card : ℝ) ≤ (1 - δ) * μ),
            bernWeightOn U w R
        ≤ ∑ R ∈ U.powerset.filter (fun R => ((R ∩ T).card : ℝ) ≤ (1 - δ) * μ),
            Real.exp (-t * ((1 - δ) * μ)) *
              (bernWeightOn U w R * Real.exp (t * ((R ∩ T).card : ℝ))) := by
          refine Finset.sum_le_sum (fun R hR => ?_)
          rcases Finset.mem_filter.mp hR with ⟨hRp, hle⟩
          have hμR := bernWeightOn_nonneg hw hRp
          have hge1 : 1 ≤ Real.exp (-t * ((1 - δ) * μ)) *
              Real.exp (t * ((R ∩ T).card : ℝ)) := by
            rw [← Real.exp_add]
            refine Real.one_le_exp ?_
            have : -t * ((1 - δ) * μ) + t * ((R ∩ T).card : ℝ) =
                (-t) * ((1 - δ) * μ - ((R ∩ T).card : ℝ)) := by ring
            rw [this]; exact mul_nonneg (by linarith) (by linarith)
          nlinarith
      _ ≤ ∑ R ∈ U.powerset,
            Real.exp (-t * ((1 - δ) * μ)) *
              (bernWeightOn U w R * Real.exp (t * ((R ∩ T).card : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun R hR _ => ?_)
          have hμR := bernWeightOn_nonneg hw hR
          positivity
  rw [bernWeightOn_mgf U T hTU w t] at hmarkov
  have hexp_t : Real.exp t = 1 - δ := Real.exp_log (by linarith)
  have hprod : ∏ i ∈ T, (w i * Real.exp t + (1 - w i)) ≤ Real.exp (-δ * μ) := by
    calc ∏ i ∈ T, (w i * Real.exp t + (1 - w i))
        ≤ ∏ i ∈ T, Real.exp (w i * (Real.exp t - 1)) := by
          refine Finset.prod_le_prod (fun i hi => ?_) (fun i _ => ?_)
          · have h1 := (hw i (hTU hi)).1; have h2 := (hw i (hTU hi)).2; positivity
          · have h := Real.add_one_le_exp (w i * (Real.exp t - 1))
            linarith
      _ = Real.exp (∑ i ∈ T, w i * (Real.exp t - 1)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-δ * μ) := by
          rw [← Finset.sum_mul, hexp_t]; congr 1; dsimp [μ]; ring
  calc ∑ R ∈ U.powerset.filter (fun R => ((R ∩ T).card : ℝ) ≤ (1 - δ) * μ),
          bernWeightOn U w R
      ≤ Real.exp (-t * ((1 - δ) * μ)) * Real.exp (-δ * μ) :=
        le_trans hmarkov (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
    _ = Real.exp (-((1 - δ) * Real.log (1 - δ) + δ) * μ) := by
        rw [← Real.exp_add]; congr 1; dsimp [t]; ring
    _ ≤ Real.exp (-(δ ^ 2 / 2) * μ) := by
        refine Real.exp_le_exp.mpr ?_
        have hphi := chernoff_lower_phi hδ0.le hδ1
        nlinarith

/-- **Finite-Sum Multiplicative Chernoff Upper Tail (Unconditionally Proved).** -/
theorem bernWeightOn_chernoff_upper {α : Type*} [DecidableEq α]
    (U T : Finset α) (hTU : T ⊆ U) (w : α → ℝ) (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let μ : ℝ := ∑ i ∈ T, w i
    ∑ R ∈ U.powerset.filter (fun R => (1 + δ) * μ ≤ ((R ∩ T).card : ℝ)),
      bernWeightOn U w R ≤ Real.exp (-(δ ^ 2 / 3) * μ) := by
  classical
  intro μ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg (fun i hi => (hw i (hTU hi)).1)
  set t : ℝ := Real.log (1 + δ)
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have hmarkov :
      ∑ R ∈ U.powerset.filter (fun R => (1 + δ) * μ ≤ ((R ∩ T).card : ℝ)),
        bernWeightOn U w R ≤
      Real.exp (-t * ((1 + δ) * μ)) *
        ∑ R ∈ U.powerset, bernWeightOn U w R * Real.exp (t * ((R ∩ T).card : ℝ)) := by
    conv_rhs => rw [Finset.mul_sum]
    calc ∑ R ∈ U.powerset.filter (fun R => (1 + δ) * μ ≤ ((R ∩ T).card : ℝ)),
            bernWeightOn U w R
        ≤ ∑ R ∈ U.powerset.filter (fun R => (1 + δ) * μ ≤ ((R ∩ T).card : ℝ)),
            Real.exp (-t * ((1 + δ) * μ)) *
              (bernWeightOn U w R * Real.exp (t * ((R ∩ T).card : ℝ))) := by
          refine Finset.sum_le_sum (fun R hR => ?_)
          rcases Finset.mem_filter.mp hR with ⟨hRp, hge⟩
          have hμR := bernWeightOn_nonneg hw hRp
          have hge1 : 1 ≤ Real.exp (-t * ((1 + δ) * μ)) *
              Real.exp (t * ((R ∩ T).card : ℝ)) := by
            rw [← Real.exp_add]
            refine Real.one_le_exp ?_
            have : -t * ((1 + δ) * μ) + t * ((R ∩ T).card : ℝ) =
                t * (((R ∩ T).card : ℝ) - (1 + δ) * μ) := by ring
            rw [this]; exact mul_nonneg ht_pos.le (by linarith)
          nlinarith
      _ ≤ ∑ R ∈ U.powerset,
            Real.exp (-t * ((1 + δ) * μ)) *
              (bernWeightOn U w R * Real.exp (t * ((R ∩ T).card : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun R hR _ => ?_)
          have hμR := bernWeightOn_nonneg hw hR
          positivity
  rw [bernWeightOn_mgf U T hTU w t] at hmarkov
  have hexp_t : Real.exp t = 1 + δ := Real.exp_log (by linarith)
  have hprod : ∏ i ∈ T, (w i * Real.exp t + (1 - w i)) ≤ Real.exp (δ * μ) := by
    calc ∏ i ∈ T, (w i * Real.exp t + (1 - w i))
        ≤ ∏ i ∈ T, Real.exp (w i * (Real.exp t - 1)) := by
          refine Finset.prod_le_prod (fun i hi => ?_) (fun i _ => ?_)
          · have h1 := (hw i (hTU hi)).1; have h2 := (hw i (hTU hi)).2; positivity
          · have h := Real.add_one_le_exp (w i * (Real.exp t - 1))
            linarith
      _ = Real.exp (∑ i ∈ T, w i * (Real.exp t - 1)) := (Real.exp_sum _ _).symm
      _ = Real.exp (δ * μ) := by
          rw [← Finset.sum_mul, hexp_t]; congr 1; dsimp [μ]; ring
  calc ∑ R ∈ U.powerset.filter (fun R => (1 + δ) * μ ≤ ((R ∩ T).card : ℝ)),
          bernWeightOn U w R
      ≤ Real.exp (-t * ((1 + δ) * μ)) * Real.exp (δ * μ) :=
        le_trans hmarkov (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
    _ = Real.exp (-((1 + δ) * Real.log (1 + δ) - δ) * μ) := by
        rw [← Real.exp_add]; congr 1; dsimp [t]; ring
    _ ≤ Real.exp (-(δ ^ 2 / 3) * μ) := by
        refine Real.exp_le_exp.mpr ?_
        have hphi := chernoff_upper_phi hδ0.le hδ1
        nlinarith

end HoeffdingAndChernoff

section GeneralBernoulliBridges

/-- **General Discrete-to-Fractional Bernoulli Cap Lift (Unconditionally Proved via Hoeffding).**
Given `G'` on `m ≥ 2` vertices with positive combinatorial density `p' = d(G') > 0` and
quadratic density `ρ' = (1 - 1/m) p'`, suppose `G'` satisfies the discrete cap at scale `γ_0`:
`2 e_{G'}(S) ≤ (1 + ε_0) p' |S|(|S| - 1)` for all `|S| ≥ γ_0 m`.
Then for any `β_cap > γ_0 > 0` and `δ_tail ≥ 0` satisfying the exact Hoeffding tail bound
`(γ_0 / β_cap)^2 * (m^2 / 2) * exp(-2 (β_cap - γ_0)^2 m) ≤ δ_tail`,
we have `HasFractionalCap (adjMat G') β_cap ((1 + ε_0 + δ_tail) * ρ')`. -/
theorem lemma3_2_bernoulli_cap_general {m : ℕ} (hm_ge2 : 2 ≤ m)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {γ_0 β_cap ε_0 δ_tail : ℝ}
    (hγ0_pos : 0 < γ_0) (hγ_lt_β : γ_0 < β_cap) (hε0_nonneg : 0 ≤ ε_0)
    (hp'_pos : 0 < combDensity G' Finset.univ)
    (hdisc : ∀ S : Finset (Fin m),
      γ_0 * (m : ℝ) ≤ (S.card : ℝ) →
      (doubleEdgeCount G' S : ℝ) ≤
        (1 + ε_0) * combDensity G' Finset.univ * ((S.card : ℝ) * ((S.card : ℝ) - 1)))
    (htail : (γ_0 / β_cap) ^ 2 * ((m : ℝ) ^ 2 / 2) *
        Real.exp (-2 * (β_cap - γ_0) ^ 2 * (m : ℝ)) ≤ δ_tail) :
    HasFractionalCap (adjMat G') β_cap ((1 + ε_0 + δ_tail) * quadDensity G' Finset.univ) := by
  classical
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hβ_pos : 0 < β_cap := lt_trans hγ0_pos hγ_lt_β
  set p' : ℝ := combDensity G' Finset.univ
  set ρ' : ℝ := quadDensity G' Finset.univ
  have hρ'_eq : ρ' = (1 - 1 / (m : ℝ)) * p' := by
    dsimp [ρ', p']
    have h := quadDensity_eq_combDensity G' Finset.univ (by simpa using hm_ge2)
    simpa using h
  have hρ'_lb : 2 / ((m : ℝ) ^ 2) ≤ ρ' := by
    dsimp [ρ', quadDensity]
    rw [Fintype.card_fin]
    have h2e : 2 ≤ doubleEdgeCount G' Finset.univ :=
      doubleEdgeCount_pos_of_combDensity_pos G' Finset.univ hp'_pos
    exact div_le_div_of_nonneg_right (by exact_mod_cast h2e) (sq_nonneg _)
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le (by positivity) hρ'_lb
  intro w hw hsum_ge
  set W : ℝ := ∑ i : Fin m, w i
  set γ : ℝ := W / (m : ℝ)
  have hW_eq : W = γ * (m : ℝ) := (div_mul_cancel₀ W hmpos.ne').symm
  have hγ_ge_β : β_cap ≤ γ := (le_div_iff₀ hmpos).mpr hsum_ge
  have hW_pos : 0 < W := lt_of_lt_of_le (mul_pos hβ_pos hmpos) hsum_ge
  have hpt : ∀ R ∈ (Finset.univ : Finset (Fin m)).powerset,
      (doubleEdgeCount G' R : ℝ) ≤
        (1 + ε_0) * p' * ((R.card : ℝ) * ((R.card : ℝ) - 1)) +
        (if (R.card : ℝ) < γ_0 * (m : ℝ) then (γ_0 * (m : ℝ)) ^ 2 else 0) := by
    intro R _
    by_cases hlt : (R.card : ℝ) < γ_0 * (m : ℝ)
    · simp only [hlt, ↓reduceIte]
      have hde_le : (doubleEdgeCount G' R : ℝ) ≤ (R.card : ℝ) * ((R.card : ℝ) - 1) := by
        rcases Nat.eq_zero_or_pos R.card with h0 | hpos
        · have hR0 : R = ∅ := Finset.card_eq_zero.mp h0
          rw [hR0]; unfold doubleEdgeCount; simp
        · have hle := doubleEdgeCount_le_mul_sub_one G' R
          have hcast : ((R.card - 1 : ℕ) : ℝ) = (R.card : ℝ) - 1 := by
            rw [Nat.cast_sub hpos, Nat.cast_one]
          calc (doubleEdgeCount G' R : ℝ) ≤ ((R.card * (R.card - 1) : ℕ) : ℝ) := by exact_mod_cast hle
            _ = (R.card : ℝ) * ((R.card : ℝ) - 1) := by rw [Nat.cast_mul, hcast]
      have hcard_sq : (R.card : ℝ) * ((R.card : ℝ) - 1) ≤ (γ_0 * (m : ℝ)) ^ 2 := by
        have h0 : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hnonneg : 0 ≤ (1 + ε_0) * p' * ((R.card : ℝ) * ((R.card : ℝ) - 1)) := by
        have h1 : 0 ≤ (R.card : ℝ) * ((R.card : ℝ) - 1) := by
          rcases Nat.eq_zero_or_pos R.card with h0 | hpos
          · rw [h0]; norm_num
          · have : (1 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hpos
            nlinarith
        exact mul_nonneg (mul_nonneg (by linarith) hp'_pos.le) h1
      linarith
    · simp only [hlt, ↓reduceIte, add_zero]
      exact hdisc R (not_lt.mp hlt)
  have hexp_le : quadForm (adjMat G') w ≤
      (1 + ε_0) * p' * (W ^ 2 - ∑ i : Fin m, (w i) ^ 2) +
      (γ_0 * (m : ℝ)) ^ 2 *
        ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun R => (R.card : ℝ) < γ_0 * (m : ℝ)),
          bernWeightOn Finset.univ w R := by
    rw [← bernWeightOn_exp_doubleEdgeCount G' w, ← bernWeightOn_exp_card_mul_sub_one w]
    have hsum1 : ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset,
        bernWeightOn Finset.univ w R * (doubleEdgeCount G' R : ℝ) ≤
        ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset,
          bernWeightOn Finset.univ w R *
            ((1 + ε_0) * p' * ((R.card : ℝ) * ((R.card : ℝ) - 1)) +
            (if (R.card : ℝ) < γ_0 * (m : ℝ) then (γ_0 * (m : ℝ)) ^ 2 else 0)) := by
      refine Finset.sum_le_sum (fun R hR =>
        mul_le_mul_of_nonneg_left (hpt R hR) (bernWeightOn_nonneg (fun i _ => hw i) hR))
    have hsplit : ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset,
        bernWeightOn Finset.univ w R *
          ((1 + ε_0) * p' * ((R.card : ℝ) * ((R.card : ℝ) - 1)) +
          (if (R.card : ℝ) < γ_0 * (m : ℝ) then (γ_0 * (m : ℝ)) ^ 2 else 0)) =
        (1 + ε_0) * p' *
          (∑ R ∈ (Finset.univ : Finset (Fin m)).powerset,
            bernWeightOn Finset.univ w R * ((R.card : ℝ) * ((R.card : ℝ) - 1))) +
        (γ_0 * (m : ℝ)) ^ 2 *
          ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun R => (R.card : ℝ) < γ_0 * (m : ℝ)),
            bernWeightOn Finset.univ w R := by
      have h1 : ∀ R ∈ (Finset.univ : Finset (Fin m)).powerset,
          bernWeightOn Finset.univ w R *
            ((1 + ε_0) * p' * ((R.card : ℝ) * ((R.card : ℝ) - 1)) +
            (if (R.card : ℝ) < γ_0 * (m : ℝ) then (γ_0 * (m : ℝ)) ^ 2 else 0)) =
          (1 + ε_0) * p' * (bernWeightOn Finset.univ w R * ((R.card : ℝ) * ((R.card : ℝ) - 1))) +
          (if (R.card : ℝ) < γ_0 * (m : ℝ) then (γ_0 * (m : ℝ)) ^ 2 * bernWeightOn Finset.univ w R else 0) := by
        intro R _; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum, Finset.sum_filter]
    linarith
  have hcs : W ^ 2 / (m : ℝ) ≤ ∑ i : Fin m, (w i) ^ 2 := by
    rw [div_le_iff₀ hmpos]
    have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin m)) w
    rw [Finset.card_univ, Fintype.card_fin] at h
    linarith
  have hmain_term : (1 + ε_0) * p' * (W ^ 2 - ∑ i : Fin m, (w i) ^ 2) ≤
      (1 + ε_0) * ρ' * W ^ 2 := by
    have hdiff : W ^ 2 - ∑ i : Fin m, (w i) ^ 2 ≤ (1 - 1 / (m : ℝ)) * W ^ 2 := by
      have : (1 - 1 / (m : ℝ)) * W ^ 2 = W ^ 2 - W ^ 2 / (m : ℝ) := by ring
      linarith
    have hfac : 0 ≤ (1 + ε_0) * p' := by positivity
    calc (1 + ε_0) * p' * (W ^ 2 - ∑ i : Fin m, (w i) ^ 2)
        ≤ (1 + ε_0) * p' * ((1 - 1 / (m : ℝ)) * W ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff hfac
      _ = (1 + ε_0) * ρ' * W ^ 2 := by rw [hρ'_eq]; ring
  have hhoeff := bernWeightOn_hoeffding_lower w hw γ γ_0 hW_eq (by linarith)
  have hgap : (β_cap - γ_0) ^ 2 ≤ (γ - γ_0) ^ 2 := by
    have h1 : 0 ≤ β_cap - γ_0 := by linarith
    have h2 : β_cap - γ_0 ≤ γ - γ_0 := by linarith
    nlinarith
  have htail_exp : Real.exp (-2 * (γ - γ_0) ^ 2 * (m : ℝ)) ≤
      Real.exp (-2 * (β_cap - γ_0) ^ 2 * (m : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hγ0_W : (γ_0 * (m : ℝ)) ^ 2 ≤ (γ_0 / β_cap) ^ 2 * W ^ 2 := by
    have h1 : γ_0 * (m : ℝ) ≤ (γ_0 / β_cap) * W := by
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (div_pos hγ0_pos hβ_pos).le
      have hlhs : γ_0 / β_cap * (β_cap * (m : ℝ)) = γ_0 * (m : ℝ) := by field_simp [hβ_pos.ne']
      linarith
    have h0 : 0 ≤ γ_0 * (m : ℝ) := mul_nonneg hγ0_pos.le hmpos.le
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0 h1 2
  have htail_num : (γ_0 / β_cap) ^ 2 * Real.exp (-2 * (β_cap - γ_0) ^ 2 * (m : ℝ)) ≤
      δ_tail * ρ' := by
    have h1 : (γ_0 / β_cap) ^ 2 * Real.exp (-2 * (β_cap - γ_0) ^ 2 * (m : ℝ)) =
        (2 / (m : ℝ) ^ 2) *
          ((γ_0 / β_cap) ^ 2 * ((m : ℝ) ^ 2 / 2) * Real.exp (-2 * (β_cap - γ_0) ^ 2 * (m : ℝ))) := by
      field_simp
    calc (γ_0 / β_cap) ^ 2 * Real.exp (-2 * (β_cap - γ_0) ^ 2 * (m : ℝ))
        = (2 / (m : ℝ) ^ 2) *
            ((γ_0 / β_cap) ^ 2 * ((m : ℝ) ^ 2 / 2) * Real.exp (-2 * (β_cap - γ_0) ^ 2 * (m : ℝ))) := h1
      _ ≤ (2 / (m : ℝ) ^ 2) * δ_tail :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ ρ' * δ_tail :=
          mul_le_mul_of_nonneg_right hρ'_lb (le_trans (by positivity) htail)
      _ = δ_tail * ρ' := mul_comm _ _
  have htail_tot : (γ_0 * (m : ℝ)) ^ 2 *
      ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun R => (R.card : ℝ) < γ_0 * (m : ℝ)),
        bernWeightOn Finset.univ w R ≤ δ_tail * ρ' * W ^ 2 := by
    have hsum_nonneg : 0 ≤ ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset.filter
        (fun R => (R.card : ℝ) < γ_0 * (m : ℝ)), bernWeightOn Finset.univ w R :=
      Finset.sum_nonneg (fun R hR => bernWeightOn_nonneg (fun i _ => hw i) (Finset.mem_filter.mp hR).1)
    calc (γ_0 * (m : ℝ)) ^ 2 *
          ∑ R ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun R => (R.card : ℝ) < γ_0 * (m : ℝ)),
            bernWeightOn Finset.univ w R
        ≤ ((γ_0 / β_cap) ^ 2 * W ^ 2) * Real.exp (-2 * (β_cap - γ_0) ^ 2 * (m : ℝ)) :=
          mul_le_mul hγ0_W (le_trans hhoeff htail_exp) hsum_nonneg (by positivity)
      _ = W ^ 2 * ((γ_0 / β_cap) ^ 2 * Real.exp (-2 * (β_cap - γ_0) ^ 2 * (m : ℝ))) := by ring
      _ ≤ W ^ 2 * (δ_tail * ρ') := mul_le_mul_of_nonneg_left htail_num (sq_nonneg _)
      _ = δ_tail * ρ' * W ^ 2 := by ring
  have hcombine : quadForm (adjMat G') w ≤ ((1 + ε_0) + δ_tail) * ρ' * W ^ 2 := by
    linarith
  have hcoeff : (1 + ε_0) + δ_tail = 1 + ε_0 + δ_tail := by ring
  rw [hcoeff] at hcombine
  exact hcombine

/-- **General Self-Contained Bernoulli Rounding (Unconditionally Proved via Chernoff).**
Given `G'` on `m ≤ n` vertices, ANY `w ∈ [0,1]^m`, and `0 < d_min ≤ ∑ w_i` with
`d_min ≤ (A w)_v ≤ (1 + (11/20)ε) d_min` for all `v` with `w_v > 0`,
if `ln(2 n + 1) < (ε^2 / 192) d_min`, then there exists `R ⊆ Fin m` such that
`G'[R]` is `(1 + ε)`-nearly regular, `δ(G'[R]) ≥ 1`, and `|R| > (1 - ε / 8) * ∑ w_i`. -/
theorem lemma3_3_bernoulli_rounding_general {m n : ℕ} (hmn : m ≤ n)
    (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i : Fin m, 0 ≤ w i ∧ w i ≤ 1)
    (d_min : ℝ) (hd_pos : 0 < d_min) (hd_le_W : d_min ≤ ∑ i : Fin m, w i)
    (hreg : ∀ v : Fin m, 0 < w v →
      d_min ≤ matVec (adjMat G') w v ∧ matVec (adjMat G') w v ≤ (1 + 11 / 20 * ε) * d_min)
    (hconc : Real.log (2 * (n : ℝ) + 1) < ε ^ 2 / 192 * d_min) :
    ∃ R : Finset (Fin m),
      IsNearlyRegular G' R (1 + ε) ∧
      HasPosMinDeg G' R ∧
      (1 - ε / 8) * (∑ i : Fin m, w i) < (R.card : ℝ) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun v => 0 < w v)
  have hwS_zero : ∀ v : Fin m, v ∉ S → w v = 0 := by
    intro v hv
    have hnot : ¬ 0 < w v := fun hpos => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩)
    linarith [(hw v).1]
  set W_S : ℝ := ∑ v ∈ S, w v
  have hWS_eq : W_S = ∑ v : Fin m, w v := by
    dsimp [W_S]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => hwS_zero v hv)]
  have hWS_le_m : W_S ≤ (m : ℝ) := by
    rw [hWS_eq]
    calc ∑ v : Fin m, w v ≤ ∑ _v : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun v _ => (hw v).2)
      _ = (m : ℝ) := by simp
  have hWS_le_n : W_S ≤ (n : ℝ) := le_trans hWS_le_m (by exact_mod_cast hmn)
  set δ_r : ℝ := ε / 8
  have hδ0 : 0 < δ_r := by dsimp [δ_r]; positivity
  have hδ1 : δ_r < 1 := by dsimp [δ_r]; linarith
  have hδ_sq3 : δ_r ^ 2 / 3 = ε ^ 2 / 192 := by dsimp [δ_r]; ring
  have hδ_sq2_ge : δ_r ^ 2 / 3 ≤ δ_r ^ 2 / 2 := by nlinarith [sq_nonneg δ_r]
  let Nv : Fin m → Finset (Fin m) := fun v => S.filter (fun u => G'.Adj v u)
  have hNv_sub : ∀ v, Nv v ⊆ S.erase v := by
    intro v u hu
    rcases Finset.mem_filter.mp hu with ⟨huS, hadj⟩
    exact Finset.mem_erase.mpr ⟨(G'.ne_of_adj hadj).symm, huS⟩
  have hv_not_Nv : ∀ v, v ∉ Nv v := fun v h => G'.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hdeg_eq_inter : ∀ R : Finset (Fin m), R ⊆ S → ∀ v : Fin m,
      degIn G' R v = (R ∩ Nv v).card := by
    intro R hRS v
    unfold degIn Nv
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨huR, hadj⟩; exact ⟨huR, hRS huR, hadj⟩
    · rintro ⟨huR, _, hadj⟩; exact ⟨huR, hadj⟩
  have hmean_deg : ∀ v : Fin m, ∑ u ∈ Nv v, w u = matVec (adjMat G') w v := by
    intro v
    unfold matVec Nv adjMat
    have h1 : ∑ u : Fin m, (if G'.Adj v u then (1 : ℝ) else 0) * w u =
        ∑ u ∈ S, (if G'.Adj v u then w u else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> ring)
      · intro u _ huS
        rw [hwS_zero u huS, mul_zero]
    rw [h1, ← Finset.sum_filter (p := fun u => G'.Adj v u)]
  let BadSize : Finset (Fin m) → Prop := fun R => (R.card : ℝ) ≤ (1 - δ_r) * W_S
  let BadLow : Fin m → Finset (Fin m) → Prop :=
    fun v R => v ∈ R ∧ ((R ∩ Nv v).card : ℝ) ≤ (1 - δ_r) * matVec (adjMat G') w v
  let BadHigh : Fin m → Finset (Fin m) → Prop :=
    fun v R => v ∈ R ∧ (1 + δ_r) * matVec (adjMat G') w v ≤ ((R ∩ Nv v).card : ℝ)
  let Bad : Finset (Fin m) → Prop :=
    fun R => BadSize R ∨ ∃ v ∈ S, BadLow v R ∨ BadHigh v R
  have hprob_size : ∑ R ∈ S.powerset.filter BadSize, bernWeightOn S w R ≤
      Real.exp (-(ε ^ 2 / 192) * d_min) := by
    have hch := bernWeightOn_chernoff_lower S S (Finset.Subset.refl S) w
      (fun i _ => hw i) hδ0 hδ1
    have hfilt : S.powerset.filter BadSize =
        S.powerset.filter (fun R => ((R ∩ S).card : ℝ) ≤ (1 - δ_r) * W_S) := by
      ext R
      simp only [Finset.mem_filter, BadSize, W_S]
      constructor
      · rintro ⟨hRp, hle⟩
        have hRS : R ∩ S = R := Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hRp)
        exact ⟨hRp, by rwa [hRS]⟩
      · rintro ⟨hRp, hle⟩
        have hRS : R ∩ S = R := Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hRp)
        exact ⟨hRp, by rwa [hRS] at hle⟩
    rw [hfilt]
    calc ∑ R ∈ S.powerset.filter (fun R => ((R ∩ S).card : ℝ) ≤ (1 - δ_r) * W_S), bernWeightOn S w R
        ≤ Real.exp (-(δ_r ^ 2 / 2) * W_S) := hch
      _ ≤ Real.exp (-(ε ^ 2 / 192) * d_min) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← hδ_sq3]
          nlinarith [hWS_eq, hd_le_W, hδ_sq2_ge]
  have hprob_v : ∀ v ∈ S,
      (∑ R ∈ S.powerset.filter (BadLow v), bernWeightOn S w R) +
      (∑ R ∈ S.powerset.filter (BadHigh v), bernWeightOn S w R) ≤
      2 * w v * Real.exp (-(ε ^ 2 / 192) * d_min) := by
    intro v hvS
    have hdv_ge : d_min ≤ matVec (adjMat G') w v := (hreg v (Finset.mem_filter.mp hvS).2).1
    have hlow : ∑ R ∈ S.powerset.filter (BadLow v), bernWeightOn S w R ≤
        w v * Real.exp (-(ε ^ 2 / 192) * d_min) := by
      have hind := sum_bernWeightOn_indep_event S (Nv v) w hvS (hv_not_Nv v)
        (fun T => (T.card : ℝ) ≤ (1 - δ_r) * matVec (adjMat G') w v)
      have heq : S.powerset.filter (BadLow v) =
          S.powerset.filter (fun R => v ∈ R ∧ ((R ∩ Nv v).card : ℝ) ≤ (1 - δ_r) * matVec (adjMat G') w v) := rfl
      rw [heq, hind]
      have hch := bernWeightOn_chernoff_lower (S.erase v) (Nv v) (hNv_sub v) w
        (fun i _ => hw i) hδ0 hδ1
      rw [hmean_deg v] at hch
      have hexp : Real.exp (-(δ_r ^ 2 / 2) * matVec (adjMat G') w v) ≤
          Real.exp (-(ε ^ 2 / 192) * d_min) := by
        refine Real.exp_le_exp.mpr ?_
        rw [← hδ_sq3]; nlinarith [hdv_ge, hδ_sq2_ge]
      exact mul_le_mul_of_nonneg_left (le_trans hch hexp) (hw v).1
    have hhigh : ∑ R ∈ S.powerset.filter (BadHigh v), bernWeightOn S w R ≤
        w v * Real.exp (-(ε ^ 2 / 192) * d_min) := by
      have hind := sum_bernWeightOn_indep_event S (Nv v) w hvS (hv_not_Nv v)
        (fun T => (1 + δ_r) * matVec (adjMat G') w v ≤ (T.card : ℝ))
      have heq : S.powerset.filter (BadHigh v) =
          S.powerset.filter (fun R => v ∈ R ∧ (1 + δ_r) * matVec (adjMat G') w v ≤ ((R ∩ Nv v).card : ℝ)) := rfl
      rw [heq, hind]
      have hch := bernWeightOn_chernoff_upper (S.erase v) (Nv v) (hNv_sub v) w
        (fun i _ => hw i) hδ0 hδ1.le
      rw [hmean_deg v] at hch
      have hexp : Real.exp (-(δ_r ^ 2 / 3) * matVec (adjMat G') w v) ≤
          Real.exp (-(ε ^ 2 / 192) * d_min) := by
        refine Real.exp_le_exp.mpr ?_
        rw [← hδ_sq3]; nlinarith [hdv_ge]
      exact mul_le_mul_of_nonneg_left (le_trans hch hexp) (hw v).1
    linarith
  have hbad_union : ∑ R ∈ S.powerset.filter Bad, bernWeightOn S w R ≤
      (∑ R ∈ S.powerset.filter BadSize, bernWeightOn S w R) +
      ∑ v ∈ S, ((∑ R ∈ S.powerset.filter (BadLow v), bernWeightOn S w R) +
                (∑ R ∈ S.powerset.filter (BadHigh v), bernWeightOn S w R)) := by
    have hpt : ∀ R ∈ S.powerset.filter Bad,
        bernWeightOn S w R ≤
        (if BadSize R then bernWeightOn S w R else 0) +
        ∑ v ∈ S, ((if BadLow v R then bernWeightOn S w R else 0) +
                  (if BadHigh v R then bernWeightOn S w R else 0)) := by
      intro R hR
      rcases Finset.mem_filter.mp hR with ⟨hRp, hBad⟩
      have hμ := bernWeightOn_nonneg (fun i _ => hw i) hRp
      have hsum_nonneg : ∀ v ∈ S, 0 ≤ (if BadLow v R then bernWeightOn S w R else 0) +
          (if BadHigh v R then bernWeightOn S w R else 0) := by
        intro v _; split_ifs <;> linarith
      rcases hBad with hSz | ⟨v, hvS, hLo | hHi⟩
      · simp only [hSz, ↓reduceIte]
        have : 0 ≤ ∑ v ∈ S, ((if BadLow v R then bernWeightOn S w R else 0) +
            (if BadHigh v R then bernWeightOn S w R else 0)) := Finset.sum_nonneg hsum_nonneg
        linarith
      · have h1 : 0 ≤ (if BadSize R then bernWeightOn S w R else 0) := by split_ifs <;> linarith
        have h2 : bernWeightOn S w R ≤
            (if BadLow v R then bernWeightOn S w R else 0) +
            (if BadHigh v R then bernWeightOn S w R else 0) := by
          simp only [hLo, ↓reduceIte]; split_ifs <;> linarith
        have h3 : (if BadLow v R then bernWeightOn S w R else 0) +
            (if BadHigh v R then bernWeightOn S w R else 0) ≤
            ∑ u ∈ S, ((if BadLow u R then bernWeightOn S w R else 0) +
                      (if BadHigh u R then bernWeightOn S w R else 0)) :=
          Finset.single_le_sum hsum_nonneg hvS
        linarith
      · have h1 : 0 ≤ (if BadSize R then bernWeightOn S w R else 0) := by split_ifs <;> linarith
        have h2 : bernWeightOn S w R ≤
            (if BadLow v R then bernWeightOn S w R else 0) +
            (if BadHigh v R then bernWeightOn S w R else 0) := by
          simp only [hHi, ↓reduceIte]; split_ifs <;> linarith
        have h3 : (if BadLow v R then bernWeightOn S w R else 0) +
            (if BadHigh v R then bernWeightOn S w R else 0) ≤
            ∑ u ∈ S, ((if BadLow u R then bernWeightOn S w R else 0) +
                      (if BadHigh u R then bernWeightOn S w R else 0)) :=
          Finset.single_le_sum hsum_nonneg hvS
        linarith
    calc ∑ R ∈ S.powerset.filter Bad, bernWeightOn S w R
        ≤ ∑ R ∈ S.powerset.filter Bad,
            ((if BadSize R then bernWeightOn S w R else 0) +
             ∑ v ∈ S, ((if BadLow v R then bernWeightOn S w R else 0) +
                       (if BadHigh v R then bernWeightOn S w R else 0))) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ R ∈ S.powerset,
            ((if BadSize R then bernWeightOn S w R else 0) +
             ∑ v ∈ S, ((if BadLow v R then bernWeightOn S w R else 0) +
                       (if BadHigh v R then bernWeightOn S w R else 0))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun R hR _ => ?_)
          have hμ := bernWeightOn_nonneg (fun i _ => hw i) hR
          refine add_nonneg (by split_ifs <;> linarith) (Finset.sum_nonneg (fun v _ => by split_ifs <;> linarith))
      _ = (∑ R ∈ S.powerset.filter BadSize, bernWeightOn S w R) +
          ∑ v ∈ S, ((∑ R ∈ S.powerset.filter (BadLow v), bernWeightOn S w R) +
                    (∑ R ∈ S.powerset.filter (BadHigh v), bernWeightOn S w R)) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          · rw [← Finset.sum_filter (p := BadSize)]
          · refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [Finset.sum_add_distrib, ← Finset.sum_filter (p := BadLow v),
                ← Finset.sum_filter (p := BadHigh v)]
  have hbad_lt1 : ∑ R ∈ S.powerset.filter Bad, bernWeightOn S w R < 1 := by
    have hsum_v : ∑ v ∈ S, ((∑ R ∈ S.powerset.filter (BadLow v), bernWeightOn S w R) +
                  (∑ R ∈ S.powerset.filter (BadHigh v), bernWeightOn S w R)) ≤
        2 * W_S * Real.exp (-(ε ^ 2 / 192) * d_min) := by
      calc ∑ v ∈ S, ((∑ R ∈ S.powerset.filter (BadLow v), bernWeightOn S w R) +
                    (∑ R ∈ S.powerset.filter (BadHigh v), bernWeightOn S w R))
          ≤ ∑ v ∈ S, (2 * w v * Real.exp (-(ε ^ 2 / 192) * d_min)) :=
            Finset.sum_le_sum hprob_v
        _ = 2 * W_S * Real.exp (-(ε ^ 2 / 192) * d_min) := by
            dsimp [W_S]
            rw [Finset.mul_sum, Finset.sum_mul]
    have hbound : ∑ R ∈ S.powerset.filter Bad, bernWeightOn S w R ≤
        (2 * (n : ℝ) + 1) * Real.exp (-(ε ^ 2 / 192) * d_min) := by
      have hexp_pos : 0 < Real.exp (-(ε ^ 2 / 192) * d_min) := Real.exp_pos _
      calc ∑ R ∈ S.powerset.filter Bad, bernWeightOn S w R
          ≤ (1 + 2 * W_S) * Real.exp (-(ε ^ 2 / 192) * d_min) := by linarith
        _ ≤ (2 * (n : ℝ) + 1) * Real.exp (-(ε ^ 2 / 192) * d_min) :=
            mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
    have hlt : (2 * (n : ℝ) + 1) * Real.exp (-(ε ^ 2 / 192) * d_min) < 1 := by
      have hpos2n : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have hexp := Real.exp_lt_exp.mpr hconc
      rw [Real.exp_log hpos2n] at hexp
      rw [neg_mul, Real.exp_neg, inv_eq_one_div, mul_one_div, div_lt_one (Real.exp_pos _)]
      exact hexp
    linarith
  have hex_good : ∃ R ∈ S.powerset, ¬ Bad R := by
    by_contra hall
    push Not at hall
    have hfilt_eq : S.powerset.filter Bad = S.powerset :=
      Finset.filter_true_of_mem hall
    rw [hfilt_eq, sum_bernWeightOn_eq_one] at hbad_lt1
    linarith
  rcases hex_good with ⟨R, hRp, hgood⟩
  have hRS : R ⊆ S := Finset.mem_powerset.mp hRp
  have hnot_size : (1 - δ_r) * W_S < (R.card : ℝ) := not_le.mp (fun h => hgood (Or.inl h))
  have hdeg_bounds : ∀ v ∈ R,
      (1 - δ_r) * d_min < (degIn G' R v : ℝ) ∧
      (degIn G' R v : ℝ) < (1 + δ_r) * (1 + 11 / 20 * ε) * d_min := by
    intro v hvR
    have hvS : v ∈ S := hRS hvR
    have hnot_v : ¬ (BadLow v R ∨ BadHigh v R) := fun h => hgood (Or.inr ⟨v, hvS, h⟩)
    have hnot_lo : (1 - δ_r) * matVec (adjMat G') w v < ((R ∩ Nv v).card : ℝ) :=
      not_le.mp (fun h => hnot_v (Or.inl ⟨hvR, h⟩))
    have hnot_hi : ((R ∩ Nv v).card : ℝ) < (1 + δ_r) * matVec (adjMat G') w v :=
      not_le.mp (fun h => hnot_v (Or.inr ⟨hvR, h⟩))
    rw [← hdeg_eq_inter R hRS v] at hnot_lo hnot_hi
    have hreg_v := hreg v (Finset.mem_filter.mp hvS).2
    constructor
    · nlinarith [hreg_v.1, hδ1]
    · nlinarith [hreg_v.2, hδ0]
  refine ⟨R, ?_, ?_, ?_⟩
  · intro u hu v hv
    have hu_hi := (hdeg_bounds u hu).2
    have hv_lo := (hdeg_bounds v hv).1
    have hratio : (1 + δ_r) * (1 + 11 / 20 * ε) < (1 + ε) * (1 - δ_r) := by
      dsimp [δ_r]
      nlinarith
    nlinarith [hd_pos]
  · intro v hv
    have hv_lo := (hdeg_bounds v hv).1
    have hpos_r : (0 : ℝ) < (degIn G' R v : ℝ) := lt_trans (mul_pos (by linarith) hd_pos) hv_lo
    have hpos_n : 0 < degIn G' R v := by exact_mod_cast hpos_r
    omega
  · rw [← hWS_eq]; exact hnot_size

end GeneralBernoulliBridges

end M1SpecAKS
