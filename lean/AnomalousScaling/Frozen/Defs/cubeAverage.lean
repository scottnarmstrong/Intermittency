module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import Homogenization.CoarseGraining.Definitions

/-! # `cubeAverage` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `(∇F(x + □_l, ξ, 0; a_l))_S`, the average over `S` of the gradient of the solution in
the cube `V = x + □_l` with the field `a_l`. -/
def cubeAverage [NeZero d] {ν : ℝ} (hν : 0 < ν) (l : ℤ) (x : Vec d) (ω : ℤ → ShellField d)
    (S : Set (Vec d)) (ξ : Vec d) : Vec d :=
  volumeAverageVec S (solutionGrad (cube x l) (cube_isDomain x l) (coeffField ν l ω)
    (coeffField_isUniformlyElliptic hν l ω (cube_isDomain x l).2.1) ξ 0)

end

end AnomalousScaling
