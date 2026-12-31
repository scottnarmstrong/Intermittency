module

public import IntermittentField.Propagation.Semigroup.Norm
import IntermittentField.Propagation.Step.Step23
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! # Compactly supported test functions have a finite weighted norm

`‖f‖* < ∞` for `f ∈ C^4` with compact support (`04:171`: `f ∈ C_c^∞`). -/

public section

open Homogenization
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

private theorem pglaw_frobNorm_le (V : Fin N → Fin r → Mat d) (i : Fin N) (j : Fin r) :
    MatrixChaos.frobNorm (V i j) ≤ pgsemiFrob V := by
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (pgsemi_frob_nonneg V) ?_
  rw [pgsemi_frob_sq]
  exact (Finset.single_le_sum (f := fun j ↦ MatrixChaos.frobNorm (V i j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j, MatrixChaos.frobNorm (V i j) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- The norm of a tuple is at most its Frobenius length. -/
theorem pglaw_norm_le_frob (V : Fin N → Fin r → Mat d) : ‖V‖ ≤ pgsemiFrob V := by
  refine (pi_norm_le_iff_of_nonneg (pgsemi_frob_nonneg V)).2 fun i ↦
    (pi_norm_le_iff_of_nonneg (pgsemi_frob_nonneg V)).2 fun j ↦
      (Matrix.norm_le_iff (pgsemi_frob_nonneg V)).2 fun a b ↦ ?_
  rw [Real.norm_eq_abs]
  exact (MatrixChaos.abs_apply_le_frobNorm _ _ _).trans (pglaw_frobNorm_le V i j)

/-- A `C^4` function with compact support has a finite weighted norm `‖f‖*`. -/
theorem pglaw_norm_ne_top {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hc : HasCompactSupport f) : pgsemiNorm f ≠ ∞ := by
  obtain ⟨Fb, hFb⟩ := hc.isCompact.exists_bound_of_continuousOn pgstep_frob_continuous.continuousOn
  have hB : ∀ l : Fin 5, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ (l : ℕ) f x‖ ≤ B := fun l ↦
    (hf.continuous_iteratedFDeriv (by have := l.2; exact_mod_cast (by omega : (l : ℕ) ≤ 4))
      ).bounded_above_of_compact_support (hc.iteratedFDeriv _)
  choose B hB using hB
  have hB0 : ∀ (l : Fin 5) x, ‖iteratedFDeriv ℝ (l : ℕ) f x‖ ≤ ∑ l', |B l'| := fun l x ↦
    (hB l x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun l' ↦ |B l'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)))
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (1 + |Fb|) ^ 4 * ∑ l', |B l'|)) ?_
  refine iSup_le fun l ↦ iSup_le fun V ↦ iSup_le fun H ↦ ENNReal.ofReal_le_ofReal ?_
  have hS : 0 ≤ ∑ l', |B l'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hV : V ∈ tsupport f
  · have h1 : (1 + pgsemiFrob V) ^ (l : ℕ) ≤ (1 + |Fb|) ^ 4 := by
      have hfv : pgsemiFrob V ≤ |Fb| := by
        have := hFb V hV
        rw [Real.norm_eq_abs, abs_of_nonneg (pgsemi_frob_nonneg V)] at this
        exact this.trans (le_abs_self _)
      calc (1 + pgsemiFrob V) ^ (l : ℕ) ≤ (1 + |Fb|) ^ (l : ℕ) :=
          pow_le_pow_left₀ (by linarith [pgsemi_frob_nonneg V]) (by linarith) _
        _ ≤ (1 + |Fb|) ^ 4 := pow_le_pow_right₀ (by linarith [abs_nonneg Fb]) (by have := l.2; omega)
    have h2 : |iteratedFDeriv ℝ (l : ℕ) f V H| ≤ ∑ l', |B l'| := by
      have := (iteratedFDeriv ℝ (l : ℕ) f V).le_opNorm H.1
      rw [Real.norm_eq_abs] at this
      refine this.trans ?_
      have hp : ∏ i, ‖H.1 i‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          (pglaw_norm_le_frob (H.1 i)).trans (H.2 i)
      calc ‖iteratedFDeriv ℝ (l : ℕ) f V‖ * ∏ i, ‖H.1 i‖ ≤ (∑ l', |B l'|) * 1 :=
            mul_le_mul (hB0 l V) hp (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hS
        _ = _ := mul_one _
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  · have : iteratedFDeriv ℝ (l : ℕ) f V = 0 := by
      by_contra hne
      exact hV (support_iteratedFDeriv_subset (l : ℕ) hne)
    rw [this]
    simp only [zero_apply, abs_zero, mul_zero]
    positivity

end IntermittentField
