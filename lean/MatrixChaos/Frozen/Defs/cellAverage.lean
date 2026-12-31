module

public import MatrixChaos.Frozen.Defs.matrixIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # `cellAverage`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:308`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- The average `⨍_{Q} F(y) dy` of a matrix field over the cube
`Q = x + [-½ e^{-u}, ½ e^{-u}]^d` of side `e^{-u}` (Theorem 3.6(iii), `01-statements.tex:308`). -/
noncomputable def cellAverage (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (d * u) •
    matrixIntegral (volume.restrict {y | ∀ k, |y k - x k| ≤ Real.exp (-u) / 2}) F

end MatrixChaos
