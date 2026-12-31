module

public import Homogenization.Sobolev.Foundations.DifferenceQuotient
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Smooth spatial tests for the stationary difference quotient -/

public section

namespace SpontaneousStochasticity.Compare

open Homogenization Filter
open scoped Topology

variable {d : ℕ}

private theorem comparison_coordinateLine_deriv (i : Fin d) {φ : Vec d → ℝ}
    (hφ : Differentiable ℝ φ) (x : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (x + s • basisVec i))
      (euclideanCoordDeriv i φ (x + t • basisVec i)) t := by
  have ht := ((hasDerivAt_id t).smul_const (basisVec i)).const_add x
  have hd := (hφ (x + t • basisVec i)).hasFDerivAt.comp_hasDerivAt t ht
  simp only [one_smul] at hd
  exact hd

/-- Backward quotients of a smooth test converge pointwise to its spatial derivative. -/
theorem tendsto_comparison_backward_test (i : Fin d) {φ : Vec d → ℝ}
    (hφ : Differentiable ℝ φ) (x : Vec d) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ n, δ n ≠ 0) :
    Tendsto (fun n => euclideanBackwardDifferenceQuotient (δ n) i φ x) atTop
      (𝓝 (euclideanCoordDeriv i φ x)) := by
  have hline := comparison_coordinateLine_deriv i hφ x 0
  rw [zero_smul, add_zero] at hline
  have hδ' : Tendsto (fun n => -δ n) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_inf.mpr ⟨by simpa only [neg_zero] using hδ.neg, ?_⟩
    exact tendsto_principal.mpr (Eventually.of_forall fun n => neg_ne_zero.mpr (hδ₀ n))
  have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hline).comp hδ'
  apply hs.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, euclideanBackwardDifferenceQuotient_apply,
    euclideanCoordShift, div_eq_inv_mul, smul_eq_mul, inv_neg, neg_mul]
  ring

/-- Compact smooth tests have uniformly bounded backward quotients. -/
theorem comparison_backward_test_uniform_bound (i : Fin d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (x : Vec d), |euclideanBackwardDifferenceQuotient δ i φ x| ≤ B := by
  obtain ⟨C, hC⟩ := hc.exists_bound_iteratedFDeriv hφ 1
  let B := max C 0 * ‖basisVec i‖
  have hB : 0 ≤ B := mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hφ' : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hnorm (x : Vec d) : ‖euclideanCoordDeriv i φ x‖ ≤ B := by
    change ‖fderiv ℝ φ x (basisVec i)‖ ≤ _
    refine ((fderiv ℝ φ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (by simpa only [norm_iteratedFDeriv_one] using hC.2 1 le_rfl x : ‖fderiv ℝ φ x‖ ≤ C).trans
      (le_max_left _ _)
  refine ⟨B, hB, fun δ x => ?_⟩
  by_cases hδ : δ = 0
  · simp [hδ, hB]
  let F (t : ℝ) := φ (x + t • basisVec i)
  have hd (t : ℝ) : HasDerivAt F (euclideanCoordDeriv i φ (x + t • basisVec i)) t :=
    comparison_coordinateLine_deriv i hφ' x t
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (f := F)
    (fun t _ => (hd t).differentiableAt) (fun t _ => by rw [(hd t).deriv]; exact hnorm _)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ (-δ)) (Set.mem_univ 0)
  have hb : |F 0 - F (-δ)| ≤ B * |δ| := by
    simpa only [Real.norm_eq_abs, zero_sub, abs_neg] using hh
  rw [euclideanBackwardDifferenceQuotient_apply, abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hδ)).mpr
  simpa only [F, euclideanCoordShift, zero_smul, add_zero] using hb

end SpontaneousStochasticity.Compare
