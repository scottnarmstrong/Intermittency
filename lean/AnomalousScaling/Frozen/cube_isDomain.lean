module

import AnomalousScaling.Provider.cube_isDomain
public import AnomalousScaling.Frozen.Defs.cube

/-! # `cube_isDomain` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- Cubes are nonempty bounded open sets. -/
theorem cube_isDomain (x : Vec d) (l : ℤ) :
    IsOpen (cube x l) ∧ Bornology.IsBounded (cube x l) ∧ (cube x l).Nonempty :=
  by exact AnomalousScaling.Provider.cube_isDomain x l

end

end AnomalousScaling
