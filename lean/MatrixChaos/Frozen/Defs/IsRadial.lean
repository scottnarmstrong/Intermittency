module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # `IsRadial`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:325-328`. -/

@[expose] public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ}

/-- A function on `ℝ^d` is radial if its value depends only on `|z|` (`01-statements.tex:327`). -/
def IsRadial (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ y z : EuclideanSpace ℝ (Fin d), ‖y‖ = ‖z‖ → φ y = φ z

end MatrixChaos
