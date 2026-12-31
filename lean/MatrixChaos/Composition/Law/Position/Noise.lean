module

public import MatrixChaos.Composition.Law.Position.Gaussian
public import MatrixChaos.Composition.Instance.Covariance
public import MatrixChaos.Frozen.Defs.compSigma0Sq
import MatrixChaos.Composition.Instance.Independence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # One-point law of a time increment of the composition noise

For `Q(0) = σ₀² Id` the increment `W_{u'}(y) - W_u(y)` is `𝒩(0, ½ σ₀² (e^{-2u} - e^{-2u'}) Id)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The variance `½ (e^{-2u} - e^{-2u'})` of the time clock between `u` and `u'`. -/
private theorem integral_exp_neg_two_mul (u u' : ℝ) :
    ∫ r in u..u', Real.exp (-2 * r) = (Real.exp (-2 * u) - Real.exp (-2 * u')) / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -(Real.exp (-2 * r)) / 2)]
  · ring
  · intro r _
    have h1 : HasDerivAt (fun r : ℝ => -2 * r) (-2) r := by
      simpa using (hasDerivAt_id r).const_mul (-2 : ℝ)
    exact (h1.exp.neg.div_const 2).congr_deriv (by ring)
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The one-point law of a time increment of the composition noise. -/
theorem IsCompNoise.hasLaw_increment [IsProbabilityMeasure P] (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) (h0 : Q 0 = compSigma0Sq Q • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      0 < compSigma0Sq Q) {u u' : ℝ≥0} (huu' : u ≤ u') (y : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω => W u' ω y - W u ω y)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z =>
        Real.sqrt (compSigma0Sq Q * ((Real.exp (-2 * u) - Real.exp (-2 * u')) / 2)) • z) P := by
  refine hasLaw_of_hasGaussianLaw_cov ((hW.gaussian_increment.hasGaussianLaw_eval (u, u', y)))
    (hW.integral_increment u u' y) ?_ fun i k => ?_
  · have := Real.exp_le_exp.2 (show -2 * (u' : ℝ) ≤ -2 * u by
      linarith [(NNReal.coe_le_coe.2 huu' : (u : ℝ) ≤ u')])
    exact mul_nonneg h0.2.le (by linarith)
  · have h := hW.integral_iteratedFDeriv_increment_mul hQ huu' 0 0 i k y y (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j)
    simp only [iteratedFDeriv_zero_apply, sub_self, smul_zero, pow_zero, mul_one] at h
    dsimp only
    rw [h, intervalIntegral.integral_mul_const, integral_exp_neg_two_mul, h0.1]
    by_cases hik : i = k <;> simp [hik]; ring

end MatrixChaos
