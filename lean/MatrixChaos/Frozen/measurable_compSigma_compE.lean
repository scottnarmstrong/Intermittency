module

import MatrixChaos.Provider.measurable_compSigma_compE
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compSigma
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.compE
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # `measurable_compSigma_compE`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:235-240`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(i), last clause: `E_{s,t}(x)` and `Y_{s,t}(x)` are `𝓕_{s,t}`-measurable for
all `s ≤ t` and `x` (for `s = 0`: the field `E_s` is `𝓕_s`-measurable). -/
theorem measurable_compSigma_compE (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g) (hφ : IsCompFlow P W g φ)
    {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[compSigma P W s t] (fun ω => compInvFlow φ s t ω x) ∧
      Measurable[compSigma P W s t] (fun ω => compE φ s t ω x) :=
  by exact MatrixChaos.Provider.measurable_compSigma_compE hd hQ hW hg hφ hst x

end MatrixChaos
