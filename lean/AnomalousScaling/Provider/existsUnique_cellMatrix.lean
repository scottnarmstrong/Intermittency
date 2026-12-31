module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cubeAverage
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Model.Basic.AverageMatrix
import AnomalousScaling.Frozen.eq_solution_iff

/-! Proof of the theorem `existsUnique_cellMatrix`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem existsUnique_cellMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l)
    {z z' : Fin d → ℤ} (hz : z' - z ∈ cellIndex d n (l - 2)) (ω : ℤ → ShellField d) :
    ∃! Q : Mat d, ∀ ξ, matVecMul Q ξ = cubeAverage hν l ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) ω
      (cube ((3 : ℝ) ^ n • fun i ↦ (z' i : ℝ)) n) ξ := by
  exact Model.existsUnique_averageMatrix (cube_isDomain _ l).2.1
    (coeffField_isUniformlyElliptic hν l ω (cube_isDomain _ l).2.1) _
    (fun ξ ↦ (eq_solution_iff _ (cube_isDomain _ l) _ _ ξ 0 _).1 rfl)
    (measurableSet_cube _ n) (cell_subset_cube hl hz) (volume_cube_pos _ n)
    (volume_cube_lt_top _ n)

end

end AnomalousScaling.Provider
