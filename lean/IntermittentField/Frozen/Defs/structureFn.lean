module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.neZero_of_model

/-! # `structureFn`

Source: *The intermittent field*, `sections/01-statements.tex:31-54`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `𝒮_p(m;n) = E ⨍_{Q ∈ 𝒞_n(□_{m−2})} |𝔹_Qᵗ e'|^p` (equation (2.6), `e.cells.S`,
`01-statements.tex:49`), with `𝔹_Q` AZ's cell matrix of `y + □_n` in `□_m` (`01-statements.tex:46`). -/
@[expose] def structureFn (M : ABKModel d) (e' : Vec d) (p : ℝ) (m n : ℤ) (hl : n + 2 ≤ m) : ℝ≥0∞ :=
  haveI := neZero_of_model M
  ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
    Book.Ch02.vecNorm (matVecMul (matTranspose
      (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ p) ∂M.P.toMeasure

end

end IntermittentField
