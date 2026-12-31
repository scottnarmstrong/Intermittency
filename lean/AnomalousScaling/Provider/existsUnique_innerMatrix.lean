module

public import AnomalousScaling.Frozen.Defs.cubeAverage
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Model.Basic.AverageMatrix
import AnomalousScaling.Frozen.eq_solution_iff

/-! Proof of the theorem `existsUnique_innerMatrix`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem existsUnique_innerMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) (l : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) :
    ∃! Q : Mat d, ∀ ξ, matVecMul Q ξ = cubeAverage hν l x ω (cube x (l - 2)) ξ := by
  exact Model.existsUnique_averageMatrix (cube_isDomain x l).2.1
    (coeffField_isUniformlyElliptic hν l ω (cube_isDomain x l).2.1) _
    (fun ξ ↦ (eq_solution_iff _ (cube_isDomain x l) _ _ ξ 0 _).1 rfl)
    (measurableSet_cube x (l - 2)) (cube_sub_two_subset x l) (volume_cube_pos x (l - 2))
    (volume_cube_lt_top x (l - 2))

end

end AnomalousScaling.Provider
