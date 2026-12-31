module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Exponential moment of a squared centred Gaussian

Tilting the density by the exponential of a square changes the variance.
The new Gaussian density integrates to one.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem gaussianPDFReal_exp_sq (v : ℝ≥0) (s : ℝ)
    (hv : 0 < (v : ℝ)) (hq : 0 < 1 - 2 * s * (v : ℝ)) (x : ℝ) :
    let q := 1 - 2 * s * (v : ℝ)
    gaussianPDFReal 0 v x * Real.exp (s * x ^ 2) =
      (Real.sqrt q)⁻¹ * gaussianPDFReal 0 ((v : ℝ) / q).toNNReal x := by
  dsimp only
  let q := 1 - 2 * s * (v : ℝ)
  let A := 2 * Real.pi * (v : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have he : -(x ^ 2) / (2 * (v : ℝ)) + s * x ^ 2 =
      -(x ^ 2) / (2 * ((v : ℝ) / q)) := by
    field_simp [hv.ne', hq.ne', q]
    ring
  have hvar : (↑(((v : ℝ) / q).toNNReal) : ℝ) = (v : ℝ) / q :=
    Real.coe_toNNReal _ (div_nonneg hv.le hq.le)
  have hscale : 2 * Real.pi * ((v : ℝ) / q) = A / q := by
    simp only [A, mul_div_assoc]
  have hnormal : (Real.sqrt A)⁻¹ =
      (Real.sqrt q)⁻¹ * (Real.sqrt (A / q))⁻¹ := by
    rw [Real.sqrt_div hA.le]
    field_simp [(Real.sqrt_pos.2 hA).ne']
    exact (div_self (Real.sqrt_pos.2 hq).ne').symm
  change gaussianPDFReal 0 v x * Real.exp (s * x ^ 2) =
    (Real.sqrt q)⁻¹ * gaussianPDFReal 0 ((v : ℝ) / q).toNNReal x
  simp only [gaussianPDFReal, sub_zero, hvar]
  rw [mul_assoc, ← Real.exp_add, he, hscale]
  change (Real.sqrt A)⁻¹ * Real.exp _ = _
  rw [hnormal, mul_assoc]

/-- The nonnegative integral of the squared-Gaussian exponential tilt, including zero variance. -/
theorem lintegral_exp_sq_gaussianReal (v : ℝ≥0) (s : ℝ)
    (hq : 0 < 1 - 2 * s * (v : ℝ)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (s * x ^ 2)) ∂gaussianReal 0 v =
      ENNReal.ofReal ((Real.sqrt (1 - 2 * s * (v : ℝ)))⁻¹) := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianReal_zero_var, lintegral_dirac]
    simp
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  let q := 1 - 2 * s * (v : ℝ)
  let v' := ((v : ℝ) / q).toNNReal
  have hv'0 : v' ≠ 0 := (Real.toNNReal_pos.2 (div_pos hv' hq)).ne'
  rw [gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  have he (x : ℝ) : gaussianPDF 0 v x * ENNReal.ofReal (Real.exp (s * x ^ 2)) =
      ENNReal.ofReal ((Real.sqrt q)⁻¹) * gaussianPDF 0 v' x := by
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg q))]
    exact congrArg ENNReal.ofReal (gaussianPDFReal_exp_sq v s hv' hq x)
  simp_rw [Pi.mul_apply, he]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ hv'0,
    mul_one]

end SpontaneousStochasticity.Gaussian
