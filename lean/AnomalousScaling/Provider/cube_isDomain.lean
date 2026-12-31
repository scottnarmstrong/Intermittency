module

public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Model.Basic.Domains

/-! Proof of the theorem `cube_isDomain`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem cube_isDomain (x : Vec d) (l : ℤ) :
    IsOpen (cube x l) ∧ Bornology.IsBounded (cube x l) ∧ (cube x l).Nonempty := by
  exact Model.cube_isDomain x l

end

end AnomalousScaling.Provider
