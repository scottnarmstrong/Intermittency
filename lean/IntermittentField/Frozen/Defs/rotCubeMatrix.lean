module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.rotCube_isDomain
public import IntermittentField.Frozen.Defs.CubePair

/-! # `rotCubeMatrix`

Source: *The intermittent field*, `sections/03-block.tex:21-30`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `𝔹^{R,v}_{V,Q}` (03:28): the matrix whose `k`-th column is `⨍_{R(v+Q)} ∇F(R(v+V), e_k, 0; a_s)`,
written over AZ's `solutionGrad` on AZ's `rotCube`, as AZ's `cellMoment` writes the rotated cell
averages. -/
@[expose] def rotCubeMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) (c : CubePair d)
    (ω : ℤ → ShellField d) : Mat d :=
  Matrix.of fun i k ↦ volumeAverageVec (rotCube R (v + c.1.2.1) c.1.2.2)
    (solutionGrad (rotCube R (v + c.1.1.1) c.1.1.2) (rotCube_isDomain hR _ _)
      (coeffField ν c.1.1.2 ω)
      (coeffField_isUniformlyElliptic hν c.1.1.2 ω (rotCube_isDomain hR _ _).2.1) (Pi.single k 1) 0) i

end

end IntermittentField
