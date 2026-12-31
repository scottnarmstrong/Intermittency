module

public import AZCondensed.Frozen.Defs.cube
public import Homogenization.CoarseGraining.Definitions

/-! # `affineSlope` (Section 3.5 and Section 3.7)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The affine-fit slope on the cube, used for functions square-integrable there. -/
def affineSlope (x : Vec d) (i : ℤ) (F : Vec d → ℝ) : Vec d :=
  (12 * (3 : ℝ) ^ (-2 * i)) • volumeAverageVec (cube x i) (fun y ↦ F y • (y - x))

end

end AZCondensed
