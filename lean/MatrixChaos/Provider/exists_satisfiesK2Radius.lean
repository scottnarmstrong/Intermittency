module

public import MatrixChaos.Frozen.Defs.SatisfiesK2Radius
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Proof of `MatrixChaos.exists_satisfiesK2Radius`: non-vacuity of (K2) with support radius `R`.
The profile is a smooth bump supported in the closed ball of radius `R/2`, normalized in `L²`. -/

public section

open MeasureTheory

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem exists_satisfiesK2Radius (_hd : 1 ≤ d) {κ₀ R : ℝ} (hκ₀ : 0 < κ₀) (hR : 0 < R) :
    ∃ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2Radius k₀ κ₀ φ R := by
  let ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hc : HasCompactSupport ψ := ψ.hasCompactSupport
  have hI : 0 < ∫ x, ψ x ^ 2 := by
    refine (ψ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hc.comp_left (g := (· ^ 2)) (zero_pow two_ne_zero)) (fun x => sq_nonneg _) (x := 0) ?_
    exact pow_ne_zero 2
      (ne_of_eq_of_ne (ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le))
        one_ne_zero)
  let a : ℝ := (√(∫ x, ψ x ^ 2))⁻¹
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => a * ψ x
  refine ⟨fun z => κ₀ * ∫ y, φ y * φ (y - z), φ, hκ₀, contDiff_const.mul ψ.contDiff,
    hc.mul_left, fun z => mul_nonneg (by positivity) ψ.nonneg, ?_, ?_, fun _ => rfl⟩
  · refine (tsupport_mul_subset_right.trans ψ.tsupport_eq.subset).trans
      (Metric.closedBall_subset_ball ?_)
    change R / 2 < R
    linarith
  · simp only [φ, a, mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hI.le]
    exact inv_mul_cancel₀ hI.ne'

end MatrixChaos.Provider
