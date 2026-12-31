module

import AnomalousScaling.Provider.eq_cellMatrix_iff
public import AnomalousScaling.Frozen.Defs.cellMatrix

/-! # `eq_cellMatrix_iff` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The characterization of `Q_{V,y}`: `Q_{V,y} ξ = (∇F(V, ξ, 0; a_l))_{y + □_n}`. -/
theorem eq_cellMatrix_iff [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l)
    {z z' : Fin d → ℤ} (hz : z' - z ∈ cellIndex d n (l - 2)) (ω : ℤ → ShellField d)
    (Q : Mat d) : Q = cellMatrix hν hl hz ω ↔
      ∀ ξ, matVecMul Q ξ = cubeAverage hν l ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) ω
        (cube ((3 : ℝ) ^ n • fun i ↦ (z' i : ℝ)) n) ξ :=
  by exact AnomalousScaling.Provider.eq_cellMatrix_iff hν hl hz ω Q

end

end AnomalousScaling
