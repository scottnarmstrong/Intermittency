module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
import AnomalousScaling.Frozen.inner_smallest_scale
import IntermittentField.Frozen.cubeMatrix_eq_innerMatrix

/-! Proof of the theorem `IntermittentField.integral_cubeMatrix_eq_meanFactor` (`sections/01-statements.tex:491-510`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem integral_cubeMatrix_eq_meanFactor (M : ABKModel d) (s : ℤ) :
    haveI := neZero_of_model M
    Integrable (fun ω ↦ cubeMatrix M.nu_pos s 0 (cube 0 (s - 2)) ω) M.P.toMeasure ∧
      ∀ b : ℝ, ∫ ω, cubeMatrix M.nu_pos s 0 (cube 0 (s - 2)) ω ∂M.P.toMeasure =
        b • (1 : Mat d) ↔ b = meanFactor M s := by
  have hd := M.shellPrefix.dimension
  have := neZero_of_model M
  have h := (inner_smallest_scale d hd 1 ⟨one_pos, by norm_num⟩).1 M s M.nu M.nu_pos
  simp only [cubeMatrix_eq_innerMatrix]
  refine ⟨h.1, fun b ↦ ?_⟩
  rw [h.2.trans (rfl : _ = meanFactor M s • (1 : Mat d))]
  constructor
  · intro hb
    have h00 := congrFun (congrFun hb ⟨0, by omega⟩) ⟨0, by omega⟩
    simpa [eq_comm] using h00
  · rintro rfl
    rfl

end IntermittentField.Provider
