module

import IntermittentField.Provider.eq_rotCubeMatrix_iff
public import IntermittentField.Frozen.Defs.rotCubeMatrix

/-! # `eq_rotCubeMatrix_iff`

Source: *The intermittent field*, `sections/03-block.tex:21-30`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

open scoped Pointwise in
/-- The characterization of `𝔹^{R,v}_{V,Q}`: `𝔹^{R,v}_{V,Q} ξ = ⨍_{R(v+Q)} ∇F(R(v+V), ξ, 0; a_s)`
for every `ξ`, and it is the only such matrix. -/
theorem eq_rotCubeMatrix_iff [NeZero d] {ν : ℝ} (hν : 0 < ν) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) (c : CubePair d)
    (ω : ℤ → ShellField d) (B : Mat d) :
    B = rotCubeMatrix hν hR v c ω ↔ ∀ ξ, matVecMul B ξ =
      volumeAverageVec (rotCube R (v + c.1.2.1) c.1.2.2)
        (solutionGrad (rotCube R (v + c.1.1.1) c.1.1.2) (rotCube_isDomain hR _ _)
          (coeffField ν c.1.1.2 ω)
          (coeffField_isUniformlyElliptic hν c.1.1.2 ω (rotCube_isDomain hR _ _).2.1) ξ 0) :=
  by exact IntermittentField.Provider.eq_rotCubeMatrix_iff hν hR v c ω B

end

end IntermittentField
