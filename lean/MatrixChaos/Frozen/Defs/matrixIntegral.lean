module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib

/-! # `matrixIntegral`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:10`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- The entrywise integral of a matrix-valued function; with `μ = P` it is the expectation
`E[A]` of a random matrix, with `μ = volume` the integral `∫ A(x) dx`. -/
noncomputable def matrixIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : α → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ a, A a i j ∂μ

end MatrixChaos
