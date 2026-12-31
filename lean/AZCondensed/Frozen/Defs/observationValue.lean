module

public import AZCondensed.Frozen.Defs.Observation
public import Homogenization.CoarseGraining.Definitions
public import Algsuperdiff.Section3.Disorder.Cstar

/-! # `observationValue` (Definition 3.1, Section 3.6 and Section 6)

Scalar observation with `R = I`. The option selects a cell (none) or an
increment (some radius and offset). In the increment branch `u` is the
interior continuous representative; `du` is its weak gradient in the cell branch. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The scalar observation at `x` for an observation of scale `n`. -/
def observationValue (n : ℤ) (e' : Vec d)
    (obs : Observation d n)
    (x : Vec d) (u : Vec d → ℝ) (du : Vec d → Vec d) : ℝ :=
  match obs with
  | none => vecDot e' (volumeAverageVec (cube x n) du)
  | some rv =>
    let xυ := x + (3 : ℝ) ^ n • rv.val.2
    (u (xυ + rv.val.1 • e') - u xυ) / rv.val.1

end

end AZCondensed
