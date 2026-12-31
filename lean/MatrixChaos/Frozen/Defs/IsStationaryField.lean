module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `IsStationaryField`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:61`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random vector field `ψ` on `ℝ^d` is stationary if `ψ(· + z)` has the law of `ψ` for every
`z ∈ ℝ^d` (`01-statements.tex:61`). -/
def IsStationaryField (P : Measure Ω) (ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin d), IdentDistrib (fun ω x => ψ ω (x + z)) ψ P P

end MatrixChaos
