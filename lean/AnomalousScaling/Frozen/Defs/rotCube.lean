module

public import AnomalousScaling.Frozen.Defs.cube
public import Algsuperdiff.Section3.Disorder.Cstar

/-! # `rotCube` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The rotated cube `R(x + □_l)`. -/
def rotCube (R : Mat d) (x : Vec d) (l : ℤ) : Set (Vec d) := matVecMul R '' cube x l

end

end AnomalousScaling
