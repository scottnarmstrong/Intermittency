module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Composition.Law.Jacobian.Limit
import MatrixChaos.Frozen.IsIsotropicDivFreeCov_neg_fderiv_fderiv_apply_zero
import MatrixChaos.Frozen.tendsto_compEulerBack
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The composition chaos at integrated intensity

The law in sections/07-pf-composition.tex:75 follows from the backward Euler limit and the
covariance of a single Jacobian at a fixed point.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- At a fixed point the composition chaos has the Brownian law at the integrated intensity. -/
theorem identDistrib_compE_brownianSL_of_continuous (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g) (hg0 : ∀ r, 0 ≤ g r)
    (hφ : IsCompFlow P W g φ) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2)) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω => compE φ s t ω x)
      (brownianSL hG' (∫ r in (s : ℝ)..t, g r.toNNReal).toNNReal) P P' := by
  have := hW.gaussian.isProbabilityMeasure
  exact identDistrib_brownianSL_of_tendstoInL2_jacobian_of_continuous hd hQ hW
    (IsIsotropicDivFreeCov.neg_fderiv_fderiv_apply_zero hd hQ) hg hg0 hst x
    (tendsto_compEulerBack hd hQ hW hg hφ hst x).2 hG'

end MatrixChaos
