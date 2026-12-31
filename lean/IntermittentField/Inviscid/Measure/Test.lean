module

public import IntermittentField.Inviscid.Measure.Total
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Test functions and cutoffs for the energy measure (§7.5)

`ivmeasA_IsTest χ`: `χ ∈ C^∞_c(D)`, `D = □_0`. `ivmeasA_cutoff` is the cutoff `φ_δ` of Step 5:
`0 ≤ φ_δ ≤ 1`, `φ_δ = 1` on the sup-ball of radius `1/2 - δ`.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace IntermittentField

variable {d : ℕ}

/-- `χ ∈ C^∞_c(D)`, `D = □_0`: the test functions of (e.inv.interior). -/
@[expose] def ivmeasA_IsTest (χ : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ball (0 : Fin d → ℝ) (1 / 2)

private noncomputable def ivmeasA_bump (δ : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition (((1 / 2 - δ / 2) ^ 2 - t ^ 2) / ((1 / 2 - δ / 2) ^ 2 - (1 / 2 - δ) ^ 2))

private theorem ivmeasA_bump_contDiff (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ivmeasA_bump δ) := by
  unfold ivmeasA_bump
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem ivmeasA_bump_ne_zero {δ t : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (h : ivmeasA_bump δ t ≠ 0) : |t| < 1 / 2 - δ / 2 := by
  have hB : 0 < (1 / 2 - δ / 2) ^ 2 - (1 / 2 - δ) ^ 2 := by nlinarith
  have h0 : 0 < ((1 / 2 - δ / 2) ^ 2 - t ^ 2) / ((1 / 2 - δ / 2) ^ 2 - (1 / 2 - δ) ^ 2) := by
    by_contra hneg
    exact h (Real.smoothTransition.zero_of_nonpos (not_lt.1 hneg))
  have h1 := (div_pos_iff_of_pos_right hB).1 h0
  exact abs_lt_of_sq_lt_sq (by nlinarith) (by linarith)

/-- The cutoff `φ_δ` of Step 5. -/
theorem ivmeasA_cutoff {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∃ φ : (Fin d → ℝ) → ℝ, ivmeasA_IsTest φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∀ x ∈ closedBall (0 : Fin d → ℝ) (1 / 2 - δ), φ x = 1 := by
  have hsupp : Function.support (fun x : Fin d → ℝ ↦ ∏ i, ivmeasA_bump δ (x i)) ⊆
      closedBall (0 : Fin d → ℝ) (1 / 2 - δ / 2) := by
    intro x hx
    rw [Function.mem_support, Finset.prod_ne_zero_iff] at hx
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
    exact fun i ↦ (Real.norm_eq_abs _ ▸ (ivmeasA_bump_ne_zero hδ hδ4 (hx i (Finset.mem_univ i))).le)
  refine ⟨fun x ↦ ∏ i, ivmeasA_bump δ (x i), ⟨?_, ?_, ?_⟩, fun x ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · exact contDiff_prod fun i _ ↦ (ivmeasA_bump_contDiff δ).comp (contDiff_apply ℝ ℝ i)
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp
  · exact (closure_minimal hsupp isClosed_closedBall).trans fun x hx ↦ by
      rw [mem_closedBall, dist_zero_right] at hx; rw [mem_ball, dist_zero_right]; linarith
  · exact Finset.prod_nonneg fun i _ ↦ Real.smoothTransition.nonneg _
  · exact Finset.prod_le_one₀ (fun i _ ↦ Real.smoothTransition.nonneg _)
      fun i _ ↦ Real.smoothTransition.le_one _
  · refine Finset.prod_eq_one fun i _ ↦ Real.smoothTransition.one_of_one_le ?_
    have hxi : |x i| ≤ 1 / 2 - δ := by
      rw [mem_closedBall, dist_zero_right] at hx
      exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm x i).trans hx
    have hB : 0 < (1 / 2 - δ / 2) ^ 2 - (1 / 2 - δ) ^ 2 := by nlinarith
    rw [le_div_iff₀ hB]
    nlinarith [sq_abs (x i), abs_nonneg (x i)]

end IntermittentField
