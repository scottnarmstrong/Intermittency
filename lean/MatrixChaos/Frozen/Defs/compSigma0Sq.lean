module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `compSigma0Sq`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:209-212`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `σ₀² := Q_11(0)` (`01-statements.tex:211`), written `d⁻¹ tr Q(0)`; the two agree because `Q(0) = σ₀² Id`
(`IsIsotropicDivFreeCov.apply_zero`). -/
noncomputable def compSigma0Sq (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (Q 0).trace / d

end MatrixChaos
