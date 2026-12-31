module

public import MatrixChaos.Frozen.Defs.isoTensor

/-! # `chat`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:24-29`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- `Ĉ := 𝖢(1/2, 1/2)`. -/
noncomputable def chat (d : ℕ) : Fin d → Fin d → Fin d → Fin d → ℝ := isoTensor d (1 / 2) (1 / 2)

end MatrixChaos
