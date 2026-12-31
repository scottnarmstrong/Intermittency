module

public import MatrixChaos.Frozen.Defs.sumZero

/-! # `qrCone`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:478`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `W := {z ∈ ℝ^d : z_1 ≥ ⋯ ≥ z_d, Σ_i z_i = 0}` (`01-statements.tex:478`). -/
def qrCone (d : ℕ) : Set (Fin d → ℝ) :=
  {z | Antitone z ∧ z ∈ sumZero d}

end MatrixChaos
