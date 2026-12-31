module

public import MatrixChaos.Frozen.Defs.tensorB

/-! # `energyExponent`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:387`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `a_E := 4 b(𝖢) β² = 8 σ_S² β² / (d + 2)` (e.energy). -/
noncomputable def energyExponent (d : ℕ) (σS2 β : ℝ) : ℝ := 4 * tensorB d σS2 * β ^ 2

end MatrixChaos
