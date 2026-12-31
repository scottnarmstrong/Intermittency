module

public import AnomalousScaling.Frozen.existsUnique_cellMatrix

/-! # `cellMatrix` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The cell matrix `Q_{V,y}`, `V = x + □_l`, `x = 3^n z`, `y = 3^n z'`. -/
def cellMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l) {z z' : Fin d → ℤ}
    (hz : z' - z ∈ cellIndex d n (l - 2)) (ω : ℤ → ShellField d) : Mat d :=
  Classical.choose (existsUnique_cellMatrix hν hl hz ω)

end

end AnomalousScaling
