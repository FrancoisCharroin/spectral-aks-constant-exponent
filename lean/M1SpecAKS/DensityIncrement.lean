import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import M1SpecAKS.Defs

/-!
# Combinatorial Density Increment, Turán's Theorem, and `x / ln(3x)` Inversion

Standalone formalization of:
- `lemma3_1_density_increment`: Strong induction combinatorial density increment with exact
  per-step invariants `p_i n_i ≥ m_lb` and `(n_i - 1) p_i ≥ m_lb - 1`, and terminal discrete cap.
- `turan_indep_set_subset` & `turan_indep_set`: Elementary greedy minimum-degree Turán theorem.
- `claim_x_div_log_3x`: Elementary `x ≥ 2 M ln(6 M) → M < x / ln(3 x)` inversion lemma.
-/

open Finset BigOperators

namespace M1SpecAKS

section Lemma3_1

/-- Algebraic identity `γ_0 ^ (ln(1/p)/ln(1+ε_0)) = p ^ (ln(1/γ_0)/ln(1+ε_0))`. -/
lemma rpow_swap_log_ratio {p γ_0 ε_0 : ℝ} (hp : 0 < p) (hγ : 0 < γ_0) :
    γ_0 ^ (Real.log (1 / p) / Real.log (1 + ε_0)) =
      p ^ (Real.log (1 / γ_0) / Real.log (1 + ε_0)) := by
  rw [Real.rpow_def_of_pos hγ, Real.rpow_def_of_pos hp]
  congr 1
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  ring

/-- Algebraic identity `(1 + ε_0) ^ (ln(1/p)/ln(1+ε_0)) = 1 / p`. -/
lemma one_add_rpow_kmax {p ε_0 : ℝ} (hp : 0 < p) (hε : 0 < ε_0) :
    (1 + ε_0) ^ (Real.log (1 / p) / Real.log (1 + ε_0)) = 1 / p := by
  have h1e : 0 < 1 + ε_0 := by linarith
  have hlog_pos : 0 < Real.log (1 + ε_0) := Real.log_pos (by linarith)
  rw [Real.rpow_def_of_pos h1e]
  have hmul : Real.log (1 + ε_0) * (Real.log (1 / p) / Real.log (1 + ε_0)) = Real.log (1 / p) :=
    mul_div_cancel₀ _ hlog_pos.ne'
  rw [hmul, Real.exp_log (div_pos one_pos hp)]

/-- Exact per-step invariant helper for combinatorial density increment. -/
lemma density_step_invariant {n m : ℕ} {p γ_0 ε_0 p_i : ℝ}
    (hp : 0 < p) (hγ0 : 0 < γ_0) (hγ1 : γ_0 < 1) (hε0 : 0 < ε_0)
    (hprod_lt : (1 + ε_0) * γ_0 < 1) (i : ℕ)
    (hpi_lb : (1 + ε_0) ^ i * p ≤ p_i) (hpi_strict : 1 ≤ i → (1 + ε_0) ^ i * p < p_i)
    (hpi_le1 : p_i ≤ 1) (hni_lb : γ_0 ^ i * (n : ℝ) ≤ (m : ℝ)) :
    let k_max : ℝ := Real.log (1 / p) / Real.log (1 + ε_0)
    let m_lb : ℝ := p ^ (Real.log (1 / γ_0) / Real.log (1 + ε_0)) * (n : ℝ)
    ((i : ℝ) ≤ k_max) ∧
    (1 ≤ i → (i : ℝ) < k_max) ∧
    (m_lb ≤ (m : ℝ)) ∧
    (m_lb ≤ p_i * (m : ℝ)) ∧
    (m_lb - 1 ≤ ((m : ℝ) - 1) * p_i) := by
  intro k_max m_lb
  have h1e_pos : 0 < 1 + ε_0 := by linarith
  have hlog1e_pos : 0 < Real.log (1 + ε_0) := Real.log_pos (by linarith)
  have hpow_le : (1 + ε_0) ^ i ≤ 1 / p := by
    rw [le_div_iff₀ hp]; linarith
  have hi_le_kmax : (i : ℝ) ≤ k_max := by
    dsimp [k_max]
    rw [le_div_iff₀ hlog1e_pos]
    have hlog := Real.log_le_log (pow_pos h1e_pos i) hpow_le
    rwa [Real.log_pow] at hlog
  have hi_lt_kmax : 1 ≤ i → (i : ℝ) < k_max := by
    intro hi1
    dsimp [k_max]
    rw [lt_div_iff₀ hlog1e_pos]
    have hpow_lt : (1 + ε_0) ^ i < 1 / p := by
      rw [lt_div_iff₀ hp]; linarith [hpi_strict hi1]
    have hlog := Real.log_lt_log (pow_pos h1e_pos i) hpow_lt
    rwa [Real.log_pow] at hlog
  have hmlb_eq : m_lb = γ_0 ^ k_max * (n : ℝ) := by
    dsimp [m_lb, k_max]; rw [rpow_swap_log_ratio hp hγ0]
  have hm_ge_mlb : m_lb ≤ (m : ℝ) := by
    rw [hmlb_eq]
    have hpow : γ_0 ^ k_max ≤ γ_0 ^ (i : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le hi_le_kmax
    rw [Real.rpow_natCast] at hpow
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right hpow hn0) hni_lb
  have hprod_ge : m_lb ≤ p_i * (m : ℝ) := by
    have hstep1 : p * ((1 + ε_0) * γ_0) ^ (i : ℝ) * (n : ℝ) ≤ p_i * (m : ℝ) := by
      rw [Real.rpow_natCast, mul_pow]
      have h1 : (1 + ε_0) ^ i * p * (γ_0 ^ i * (n : ℝ)) ≤ p_i * (m : ℝ) := by
        exact mul_le_mul hpi_lb hni_lb (by positivity) (le_trans (by positivity) hpi_lb)
      linarith
    have hstep2 : p * ((1 + ε_0) * γ_0) ^ k_max * (n : ℝ) ≤
        p * ((1 + ε_0) * γ_0) ^ (i : ℝ) * (n : ℝ) := by
      have hbase_pos : 0 < (1 + ε_0) * γ_0 := mul_pos h1e_pos hγ0
      have hpow := Real.rpow_le_rpow_of_exponent_ge hbase_pos hprod_lt.le hi_le_kmax
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hpow hp.le]
    have hstep3 : p * ((1 + ε_0) * γ_0) ^ k_max * (n : ℝ) = m_lb := by
      rw [Real.mul_rpow h1e_pos.le hγ0.le, one_add_rpow_kmax hp hε0, hmlb_eq]
      field_simp
    linarith
  have hprod_m1 : m_lb - 1 ≤ ((m : ℝ) - 1) * p_i := by
    have : ((m : ℝ) - 1) * p_i = p_i * (m : ℝ) - p_i := by ring
    linarith
  exact ⟨hi_le_kmax, hi_lt_kmax, hm_ge_mlb, hprod_ge, hprod_m1⟩

/-- **Combinatorial-Density Increment & Exact `(n_i - 1) p_i ≥ m_lb - 1` Invariant.**
Produces a step count `k ≥ 0` and a strictly nested chain `chain : Fin (k + 1) → Finset (Fin n)`
from `G_0 = univ` to `G_k = U` satisfying all per-step invariants and the terminal discrete cap. -/
theorem lemma3_1_density_increment {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {p γ_0 ε_0 : ℝ}
    (hp : 0 < p) (hγ0 : 0 < γ_0) (hγ1 : γ_0 < 1) (hε0 : 0 < ε_0)
    (hprod_lt : (1 + ε_0) * γ_0 < 1)
    (hdG : p ≤ combDensity G Finset.univ)
    (hmlb_ge : 2 / γ_0 ≤ p ^ (Real.log (1 / γ_0) / Real.log (1 + ε_0)) * (n : ℝ)) :
    let m_lb : ℝ := p ^ (Real.log (1 / γ_0) / Real.log (1 + ε_0)) * (n : ℝ)
    ∃ (k : ℕ) (chain : Fin (k + 1) → Finset (Fin n)),
      chain 0 = Finset.univ ∧
      (∀ j : Fin k, chain j.succ ⊂ chain j.castSucc) ∧
      ((k : ℝ) ≤ Real.log (1 / p) / Real.log (1 + ε_0)) ∧
      (1 ≤ k → (k : ℝ) < Real.log (1 / p) / Real.log (1 + ε_0)) ∧
      (∀ j : Fin (k + 1),
        2 ≤ (chain j).card ∧
        γ_0 ^ j.val * (n : ℝ) ≤ ((chain j).card : ℝ) ∧
        m_lb ≤ ((chain j).card : ℝ) ∧
        (1 + ε_0) ^ j.val * p ≤ combDensity G (chain j) ∧
        m_lb ≤ combDensity G (chain j) * ((chain j).card : ℝ) ∧
        m_lb - 1 ≤ (((chain j).card : ℝ) - 1) * combDensity G (chain j)) ∧
      (∀ S : Finset (Fin n), S ⊆ chain ⟨k, Nat.lt_succ_self k⟩ →
        γ_0 * ((chain ⟨k, Nat.lt_succ_self k⟩).card : ℝ) ≤ (S.card : ℝ) →
        (doubleEdgeCount G S : ℝ) ≤
          (1 + ε_0) * combDensity G (chain ⟨k, Nat.lt_succ_self k⟩) *
            ((S.card : ℝ) * ((S.card : ℝ) - 1))) := by
  classical
  intro m_lb
  have hind : ∀ c : ℕ, ∀ (i : ℕ) (U₀ : Finset (Fin n)),
      U₀.card = c → 2 ≤ U₀.card →
      γ_0 ^ i * (n : ℝ) ≤ (U₀.card : ℝ) →
      (1 + ε_0) ^ i * p ≤ combDensity G U₀ →
      (1 ≤ i → (1 + ε_0) ^ i * p < combDensity G U₀) →
      ∃ (r : ℕ) (ch : Fin (r + 1) → Finset (Fin n)),
        ch 0 = U₀ ∧
        (∀ j : Fin r, ch j.succ ⊂ ch j.castSucc) ∧
        (((i + r : ℕ) : ℝ) ≤ Real.log (1 / p) / Real.log (1 + ε_0)) ∧
        (1 ≤ i + r → ((i + r : ℕ) : ℝ) < Real.log (1 / p) / Real.log (1 + ε_0)) ∧
        (∀ j : Fin (r + 1),
          2 ≤ (ch j).card ∧
          γ_0 ^ (i + j.val) * (n : ℝ) ≤ ((ch j).card : ℝ) ∧
          m_lb ≤ ((ch j).card : ℝ) ∧
          (1 + ε_0) ^ (i + j.val) * p ≤ combDensity G (ch j) ∧
          m_lb ≤ combDensity G (ch j) * ((ch j).card : ℝ) ∧
          m_lb - 1 ≤ (((ch j).card : ℝ) - 1) * combDensity G (ch j)) ∧
        (∀ S : Finset (Fin n), S ⊆ ch ⟨r, Nat.lt_succ_self r⟩ →
          γ_0 * ((ch ⟨r, Nat.lt_succ_self r⟩).card : ℝ) ≤ (S.card : ℝ) →
          (doubleEdgeCount G S : ℝ) ≤
            (1 + ε_0) * combDensity G (ch ⟨r, Nat.lt_succ_self r⟩) *
              ((S.card : ℝ) * ((S.card : ℝ) - 1))) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro i U₀ hc hU₀_ge2 hU₀_size hU₀_dens hU₀_strict
      have hU₀_le1 : combDensity G U₀ ≤ 1 := combDensity_le_one G U₀ hU₀_ge2
      have hinv₀ := density_step_invariant hp hγ0 hγ1 hε0 hprod_lt i
        hU₀_dens hU₀_strict hU₀_le1 hU₀_size
      by_cases hcap : ∀ S : Finset (Fin n), S ⊆ U₀ →
          γ_0 * (U₀.card : ℝ) ≤ (S.card : ℝ) →
          (doubleEdgeCount G S : ℝ) ≤
            (1 + ε_0) * combDensity G U₀ * ((S.card : ℝ) * ((S.card : ℝ) - 1))
      · refine ⟨0, fun _ => U₀, rfl, fun j => Fin.elim0 j,
          by simpa using hinv₀.1, by simpa using hinv₀.2.1, ?_, hcap⟩
        intro j
        have hj0 : j.val = 0 := by omega
        rw [hj0, add_zero]
        exact ⟨hU₀_ge2, hU₀_size, hinv₀.2.2.1, hU₀_dens, hinv₀.2.2.2.1, hinv₀.2.2.2.2⟩
      · push Not at hcap
        rcases hcap with ⟨S, hSU, hS_size, hS_viol⟩
        have hU₀_mlb : 2 / γ_0 ≤ (U₀.card : ℝ) := le_trans hmlb_ge hinv₀.2.2.1
        have hS_ge2_r : (2 : ℝ) ≤ (S.card : ℝ) := by
          have h1 : 2 ≤ γ_0 * (U₀.card : ℝ) := by
            have := mul_le_mul_of_nonneg_left hU₀_mlb hγ0.le
            rwa [mul_div_cancel₀ _ hγ0.ne'] at this
          linarith
        have hS_ge2 : 2 ≤ S.card := by exact_mod_cast hS_ge2_r
        have hS_den_pos : 0 < (S.card : ℝ) * ((S.card : ℝ) - 1) := by
          have : (1 : ℝ) ≤ (S.card : ℝ) - 1 := by linarith
          positivity
        have hS_dens_gt : (1 + ε_0) * combDensity G U₀ < combDensity G S := by
          unfold combDensity
          exact (lt_div_iff₀ hS_den_pos).mpr hS_viol
        have hU₀_dens_pos : 0 < combDensity G U₀ := lt_of_lt_of_le (by positivity) hU₀_dens
        have hS_ne_U₀ : S ≠ U₀ := by
          intro heq
          subst heq
          nlinarith
        have hS_ssub : S ⊂ U₀ := Finset.ssubset_iff_subset_ne.mpr ⟨hSU, hS_ne_U₀⟩
        have hS_card_lt : S.card < c := by
          rw [← hc]; exact Finset.card_lt_card hS_ssub
        have hS_size_i1 : γ_0 ^ (i + 1) * (n : ℝ) ≤ (S.card : ℝ) := by
          calc γ_0 ^ (i + 1) * (n : ℝ) = γ_0 * (γ_0 ^ i * (n : ℝ)) := by rw [pow_succ]; ring
            _ ≤ γ_0 * (U₀.card : ℝ) := mul_le_mul_of_nonneg_left hU₀_size hγ0.le
            _ ≤ (S.card : ℝ) := hS_size
        have hS_dens_i1 : (1 + ε_0) ^ (i + 1) * p < combDensity G S := by
          calc (1 + ε_0) ^ (i + 1) * p = (1 + ε_0) * ((1 + ε_0) ^ i * p) := by rw [pow_succ]; ring
            _ ≤ (1 + ε_0) * combDensity G U₀ := mul_le_mul_of_nonneg_left hU₀_dens (by linarith)
            _ < combDensity G S := hS_dens_gt
        rcases ih S.card hS_card_lt (i + 1) S rfl hS_ge2 hS_size_i1 hS_dens_i1.le
            (fun _ => hS_dens_i1) with
          ⟨r', ch', hch'_0, hch'_sub, hk_le, hk_lt, hch'_inv, hch'_cap⟩
        let ch : Fin (r' + 1 + 1) → Finset (Fin n) := Fin.cons U₀ ch'
        refine ⟨r' + 1, ch, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [ch, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, hch'_0]
            exact hS_ssub
          · simp only [ch, Fin.cons_succ, Fin.castSucc_succ]
            exact hch'_sub j'
        · have heq : i + (r' + 1) = (i + 1) + r' := by omega
          rw [heq]; exact hk_le
        · intro h1
          have heq : i + (r' + 1) = (i + 1) + r' := by omega
          rw [heq]; exact hk_lt (by omega)
        · intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [ch, Fin.cons_zero, Fin.val_zero, add_zero]
            exact ⟨hU₀_ge2, hU₀_size, hinv₀.2.2.1, hU₀_dens, hinv₀.2.2.2.1, hinv₀.2.2.2.2⟩
          · simp only [ch, Fin.cons_succ, Fin.val_succ]
            have heq : i + (j'.val + 1) = (i + 1) + j'.val := by omega
            rw [heq]
            exact hch'_inv j'
        · have hlast : ch ⟨r' + 1, Nat.lt_succ_self (r' + 1)⟩ =
              ch' ⟨r', Nat.lt_succ_self r'⟩ := rfl
          rw [hlast]
          exact hch'_cap
  rcases hind n 0 Finset.univ (by rw [Finset.card_univ, Fintype.card_fin])
      (by simpa using hn) (by simp) (by simpa using hdG) (fun h => by omega) with
    ⟨k, ch, h0, hsub, hkle, hklt, hinv, hcap⟩
  refine ⟨k, ch, h0, hsub, by simpa using hkle, by simpa using hklt, ?_, hcap⟩
  intro j
  simpa using hinv j

end Lemma3_1

section Turan

/-- **Turán's Theorem (Induced Subset Form).**
Every subset `U` contains an independent set `I ⊆ U` with `|U|^2 ≤ |I| * (2 e_G(U) + |U|)`. -/
theorem turan_indep_set_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    ∃ I : Finset (Fin n), I ⊆ U ∧ IsIndepSet G I ∧
      (U.card : ℝ) ^ 2 ≤ (I.card : ℝ) * ((doubleEdgeCount G U : ℝ) + (U.card : ℝ)) := by
  classical
  have hind : ∀ c : ℕ, ∀ U : Finset (Fin n), U.card = c →
      ∃ I : Finset (Fin n), I ⊆ U ∧ IsIndepSet G I ∧
        (U.card : ℝ) ^ 2 ≤ (I.card : ℝ) * ((doubleEdgeCount G U : ℝ) + (U.card : ℝ)) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro U hcard
      by_cases hemp : U = ∅
      · subst hemp
        refine ⟨∅, Finset.Subset.refl _, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
      · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        rcases Finset.exists_min_image U (fun u => degIn G U u) hne with ⟨v, hvU, hv_min⟩
        let d : ℕ := degIn G U v
        let Ncl : Finset (Fin n) := insert v (U.filter (fun u => G.Adj v u))
        have hNcl_sub : Ncl ⊆ U := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huF
          · exact hvU
          · exact (Finset.mem_filter.mp huF).1
        have hv_not_filt : v ∉ U.filter (fun u => G.Adj v u) :=
          fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
        have hNcl_card : Ncl.card = d + 1 := by
          dsimp [Ncl, d, degIn]
          rw [Finset.card_insert_of_notMem hv_not_filt]
        let U' : Finset (Fin n) := U \ Ncl
        have hU'_sub : U' ⊆ U := Finset.sdiff_subset
        have hU'_card : U'.card = U.card - (d + 1) := by
          rw [Finset.card_sdiff_of_subset hNcl_sub, hNcl_card]
        have hNcl_le : d + 1 ≤ U.card := by
          rw [← hNcl_card]; exact Finset.card_le_card hNcl_sub
        have hU'_lt : U'.card < c := by omega
        have hedge_drop : doubleEdgeCount G U' + d * (d + 1) ≤ doubleEdgeCount G U := by
          have hsplit : doubleEdgeCount G U =
              (∑ u ∈ U', degIn G U u) + (∑ u ∈ Ncl, degIn G U u) := by
            unfold doubleEdgeCount
            rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hNcl_sub]
          have h1 : doubleEdgeCount G U' ≤ ∑ u ∈ U', degIn G U u :=
            Finset.sum_le_sum (fun u _ => degIn_mono G hU'_sub u)
          have h2 : d * (d + 1) ≤ ∑ u ∈ Ncl, degIn G U u := by
            calc d * (d + 1) = ∑ _u ∈ Ncl, d := by
                  rw [Finset.sum_const, hNcl_card, smul_eq_mul, mul_comm]
              _ ≤ ∑ u ∈ Ncl, degIn G U u :=
                  Finset.sum_le_sum (fun u hu => hv_min u (hNcl_sub hu))
          omega
        rcases ih U'.card hU'_lt U' rfl with ⟨I', hI'_sub, hI'_ind, hI'_card⟩
        have hv_not_I' : v ∉ I' := fun h =>
          (Finset.mem_sdiff.mp (hI'_sub h)).2 (Finset.mem_insert_self v _)
        let I : Finset (Fin n) := insert v I'
        refine ⟨I, ?_, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huI'
          · exact hvU
          · exact hU'_sub (hI'_sub huI')
        · intro a ha b hb hadj
          rcases Finset.mem_insert.mp ha with rfl | haI'
          · rcases Finset.mem_insert.mp hb with rfl | hbI'
            · exact G.loopless.irrefl _ hadj
            · have hbU' := hI'_sub hbI'
              exact (Finset.mem_sdiff.mp hbU').2
                (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hU'_sub hbU', hadj⟩))
          · rcases Finset.mem_insert.mp hb with rfl | hbI'
            · have haU' := hI'_sub haI'
              exact (Finset.mem_sdiff.mp haU').2
                (Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr ⟨hU'_sub haU', (G.adj_comm _ _).mp hadj⟩))
            · exact hI'_ind a haI' b hbI' hadj
        · have hI_card : (I.card : ℝ) = (I'.card : ℝ) + 1 := by
            dsimp [I]; rw [Finset.card_insert_of_notMem hv_not_I', Nat.cast_add, Nat.cast_one]
          set D : ℝ := (doubleEdgeCount G U : ℝ) + (U.card : ℝ)
          set D' : ℝ := (doubleEdgeCount G U' : ℝ) + (U'.card : ℝ)
          set s : ℝ := (d : ℝ) + 1
          have hU'_r : (U'.card : ℝ) = (U.card : ℝ) - s := by
            rw [hU'_card, Nat.cast_sub hNcl_le, Nat.cast_add, Nat.cast_one]
          have hD'_le : D' ≤ D - s ^ 2 := by
            have hdrop_r : (doubleEdgeCount G U' : ℝ) + (d : ℝ) * ((d : ℝ) + 1) ≤
                (doubleEdgeCount G U : ℝ) := by exact_mod_cast hedge_drop
            dsimp [D', D, s]; linarith
          have hD_pos : 0 < D := by
            have : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hne.card_pos
            have : (0 : ℝ) ≤ (doubleEdgeCount G U : ℝ) := Nat.cast_nonneg _
            dsimp [D]; linarith
          rcases Nat.eq_zero_or_pos U'.card with h0 | hU'_pos
          · have hUs : (U.card : ℝ) = s := by
              have : (U'.card : ℝ) = 0 := by exact_mod_cast h0
              linarith
            have hD_ge : s ^ 2 ≤ D := by
              have h1 : 0 ≤ D' := by dsimp [D']; positivity
              linarith
            have hI1 : (1 : ℝ) ≤ (I.card : ℝ) := by
              rw [hI_card]; linarith [Nat.cast_nonneg (α := ℝ) I'.card]
            rw [hUs]; nlinarith
          · have hD'_pos : 0 < D' := by
              have : (0 : ℝ) < (U'.card : ℝ) := by exact_mod_cast hU'_pos
              have : (0 : ℝ) ≤ (doubleEdgeCount G U' : ℝ) := Nat.cast_nonneg _
              dsimp [D']; linarith
            have hI'_bound : ((U.card : ℝ) - s) ^ 2 ≤ (I'.card : ℝ) * (D - s ^ 2) := by
              rw [← hU'_r]
              exact le_trans hI'_card
                (mul_le_mul_of_nonneg_left hD'_le (Nat.cast_nonneg _))
            have hDs2_pos : 0 < D - s ^ 2 := lt_of_lt_of_le hD'_pos hD'_le
            have hkey : (U.card : ℝ) ^ 2 * (D - s ^ 2) ≤
                ((I'.card : ℝ) + 1) * D * (D - s ^ 2) := by
              have hsq : 0 ≤ (D - (U.card : ℝ) * s) ^ 2 := sq_nonneg _
              nlinarith
            rw [hI_card]
            nlinarith
  exact hind U.card U rfl

/-- **Turán's Theorem (Combinatorial-Density Form on `Fin n`).**
For any simple graph `G` on `n ≥ 2` vertices, there exists an independent set `I` with
`|I| ≥ n / ((n - 1) d(G) + 1)`. -/
theorem turan_indep_set {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) :
    ∃ I : Finset (Fin n), IsIndepSet G I ∧
      (n : ℝ) / (((n : ℝ) - 1) * combDensity G Finset.univ + 1) ≤ (I.card : ℝ) := by
  rcases turan_indep_set_subset G Finset.univ with ⟨I, _, hI_ind, hI_bound⟩
  refine ⟨I, hI_ind, ?_⟩
  rw [Finset.card_univ, Fintype.card_fin] at hI_bound
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hden_eq : (doubleEdgeCount G Finset.univ : ℝ) + (n : ℝ) =
      (n : ℝ) * (((n : ℝ) - 1) * combDensity G Finset.univ + 1) := by
    unfold combDensity
    rw [Finset.card_univ, Fintype.card_fin]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp
  have hden_pos : 0 < ((n : ℝ) - 1) * combDensity G Finset.univ + 1 := by
    have hd0 := combDensity_nonneg G Finset.univ (by simpa using hn)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  rw [hden_eq] at hI_bound
  rw [div_le_iff₀ hden_pos]
  nlinarith

end Turan

section ElementaryAnalyticHelpers

/-- Elementary rational upper bound `e < 30 / 11` (from Mathlib's `Real.exp_one_lt_d9`). -/
lemma exp_one_lt_30_div_11 : Real.exp 1 < 30 / 11 := by
  have h := Real.exp_one_lt_d9
  linarith

/-- Elementary `x / ln(3x)` inversion: for `M ≥ 1` and `x ≥ 2 M ln(6 M)`, `M < x / ln(3 x)`. -/
theorem claim_x_div_log_3x {M x : ℝ} (hM : 1 ≤ M) (hx : 2 * M * Real.log (6 * M) ≤ x) :
    M < x / Real.log (3 * x) := by
  have h6M_gt_e : Real.exp 1 < 6 * M := by
    have := exp_one_lt_30_div_11; linarith
  have hy_gt1 : 1 < Real.log (6 * M) := by
    have h := Real.log_lt_log (Real.exp_pos 1) h6M_gt_e
    rwa [Real.log_exp] at h
  set y : ℝ := Real.log (6 * M)
  set x₀ : ℝ := 2 * M * y
  have hx₀_gt2 : 2 < x₀ := by dsimp [x₀]; nlinarith
  let f : ℝ → ℝ := fun t => t / Real.log (3 * t)
  have hf_deriv : ∀ t ≥ x₀, HasDerivAt f ((Real.log (3 * t) - 1) / (Real.log (3 * t)) ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have h3t_gt_e : Real.exp 1 < 3 * t := by
      have := exp_one_lt_30_div_11; linarith
    have hlog3t_gt1 : 1 < Real.log (3 * t) := by
      have h := Real.log_lt_log (Real.exp_pos 1) h3t_gt_e
      rwa [Real.log_exp] at h
    have h3 : HasDerivAt (fun u : ℝ => 3 * u) 3 t := by
      simpa using (hasDerivAt_id t).const_mul 3
    have hlog : HasDerivAt (fun u : ℝ => Real.log (3 * u)) (3 / (3 * t)) t :=
      h3.log (by positivity)
    have hq : HasDerivAt f
        ((1 * Real.log (3 * t) - t * (3 / (3 * t))) / Real.log (3 * t) ^ 2) t :=
      (hasDerivAt_id t).fun_div hlog (by linarith)
    refine hq.congr_deriv ?_
    have hcancel : t * (3 / (3 * t)) = 1 := by field_simp [ht_pos.ne']
    rw [one_mul, hcancel]
  have hmono : MonotoneOn f (Set.Ici x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x₀) ?_ ?_ ?_
    · intro t ht; exact (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : x₀ ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      exact (hf_deriv t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : x₀ ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(hf_deriv t ht').deriv]
      have h3t_gt_e : Real.exp 1 < 3 * t := by
        have := exp_one_lt_30_div_11; linarith
      have hlog3t_gt1 : 1 < Real.log (3 * t) := by
        have h := Real.log_lt_log (Real.exp_pos 1) h3t_gt_e
        rwa [Real.log_exp] at h
      exact div_nonneg (by linarith) (sq_nonneg _)
  have hf_le : f x₀ ≤ f x := hmono (Set.mem_Ici.mpr (le_refl x₀)) hx hx
  have hlogy_lt : Real.log y < y := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    linarith
  have hlog3x0 : Real.log (3 * x₀) < 2 * y := by
    have hmul : 3 * x₀ = (6 * M) * y := by dsimp [x₀]; ring
    rw [hmul, Real.log_mul (by positivity) (by positivity)]
    dsimp [y]; linarith
  have hlog3x0_pos : 0 < Real.log (3 * x₀) := by
    refine Real.log_pos ?_; linarith
  have hfx0_gt : M < f x₀ := by
    dsimp [f, x₀]
    rw [lt_div_iff₀ hlog3x0_pos]
    nlinarith
  exact lt_of_lt_of_le hfx0_gt hf_le

/-- Elementary upper bound: for `C ≥ e` and `0 < y ≤ 1`, `y * log (C / y) ≤ log C`. -/
lemma mul_log_div_le_log {C y : ℝ} (hC : Real.exp 1 ≤ C) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    y * Real.log (C / y) ≤ Real.log C := by
  have hCpos : 0 < C := lt_of_lt_of_le (Real.exp_pos 1) hC
  have hlogC_ge1 : 1 ≤ Real.log C := by
    have h := Real.log_le_log (Real.exp_pos 1) hC
    rwa [Real.log_exp] at h
  have hsplit : Real.log (C / y) = Real.log C + Real.log (1 / y) := by
    rw [← Real.log_mul hCpos.ne' (div_pos one_pos hy0).ne']
    congr 1; ring
  have hlog_inv : y * Real.log (1 / y) ≤ 1 - y := by
    have h := Real.log_le_sub_one_of_pos (div_pos one_pos hy0)
    have hmul := mul_le_mul_of_nonneg_left h hy0.le
    have hrhs : y * (1 / y - 1) = 1 - y := by field_simp [hy0.ne']
    linarith
  rw [hsplit, mul_add]
  nlinarith

end ElementaryAnalyticHelpers

end M1SpecAKS
