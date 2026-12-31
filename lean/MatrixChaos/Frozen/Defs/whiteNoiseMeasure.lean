module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `whiteNoiseMeasure`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:342`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The measure `dz ds` on `ℝ^d × [0, ∞)` (Lebesgue measure on `ℝ^d × ℝ` restricted to
`s ≥ 0`). -/
noncomputable def whiteNoiseMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Set.Ici (0 : ℝ)))

end MatrixChaos
