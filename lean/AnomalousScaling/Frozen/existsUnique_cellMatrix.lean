module

import AnomalousScaling.Provider.existsUnique_cellMatrix
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cubeAverage

/-! # `existsUnique_cellMatrix` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- Well-definedness of the cell matrices of `V = x + □_l`, `x = 3^n z`, `l ≥ n + 2`, at the
cell `y + □_n`, `y = 3^n z' ∈ I_V`. -/
theorem existsUnique_cellMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l)
    {z z' : Fin d → ℤ} (hz : z' - z ∈ cellIndex d n (l - 2)) (ω : ℤ → ShellField d) :
    ∃! Q : Mat d, ∀ ξ, matVecMul Q ξ = cubeAverage hν l ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) ω
      (cube ((3 : ℝ) ^ n • fun i ↦ (z' i : ℝ)) n) ξ :=
  by exact AnomalousScaling.Provider.existsUnique_cellMatrix hν hl hz ω

end

end AnomalousScaling
