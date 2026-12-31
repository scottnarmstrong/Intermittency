module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # `IsPosDefKernel`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:325-328`. -/

@[expose] public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ}

/-- `k₀` is positive definite: for all points `x_1, …, x_n` the matrix `(k₀(x_i - x_j))_ij` is
positive semidefinite (in particular symmetric, so `k₀` is even). -/
def IsPosDefKernel (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
    (Matrix.of fun i j => k₀ (x i - x j)).PosSemidef

end MatrixChaos
