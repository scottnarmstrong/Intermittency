module

import MatrixChaos.Provider.exists_isWhiteNoise
public import MatrixChaos.Frozen.Defs.IsWhiteNoise

/-! # `exists_isWhiteNoise`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:342`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of `IsWhiteNoise` (not a statement of the paper): for `σ_S², σ_Ω² ≥ 0` a white noise
on `ℝ^d × [0, ∞)` with values in `sl(d)` and covariance `𝖢(σ_S², σ_Ω²)` exists. -/
theorem exists_isWhiteNoise (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsWhiteNoise P W σS2 σΩ2 :=
  by exact MatrixChaos.Provider.exists_isWhiteNoise hd hS hΩ

end MatrixChaos
