module

import IntermittentField.Provider.cubeMatrix_eq_cellMatrix
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix

/-! # `cubeMatrix_eq_cellMatrix`

Source: *The intermittent field*, `sections/01-statements.tex:46`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Bridge (`01-statements.tex:46`): on lattice cells, `𝔹_{V,Q}` is AZ's cell matrix `Q_{V,y}`. -/
theorem cubeMatrix_eq_cellMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l)
    {z z' : Fin d → ℤ} (hz : z' - z ∈ cellIndex d n (l - 2)) (ω : ℤ → ShellField d) :
    cubeMatrix hν l (latticePt n z) (cube (latticePt n z') n) ω = cellMatrix hν hl hz ω :=
  by exact IntermittentField.Provider.cubeMatrix_eq_cellMatrix hν hl hz ω

end

end IntermittentField
