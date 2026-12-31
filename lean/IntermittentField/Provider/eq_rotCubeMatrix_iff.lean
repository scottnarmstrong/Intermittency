module

public import IntermittentField.Frozen.Defs.rotCubeMatrix
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Model.Basic.AverageMatrix
import IntermittentField.Common.MatrixOfColumns

/-! Proof of the theorem `IntermittentField.eq_rotCubeMatrix_iff` (`sections/03-block.tex:21-30`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

open scoped Pointwise in
theorem eq_rotCubeMatrix_iff [NeZero d] {ν : ℝ} (hν : 0 < ν) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) (c : CubePair d)
    (ω : ℤ → ShellField d) (B : Mat d) :
    B = rotCubeMatrix hν hR v c ω ↔ ∀ ξ, matVecMul B ξ =
      volumeAverageVec (rotCube R (v + c.1.2.1) c.1.2.2)
        (solutionGrad (rotCube R (v + c.1.1.1) c.1.1.2) (rotCube_isDomain hR _ _)
          (coeffField ν c.1.1.2 ω)
          (coeffField_isUniformlyElliptic hν c.1.1.2 ω (rotCube_isDomain hR _ _).2.1) ξ 0) :=
  eq_matrix_of_columns_iff _ _ _ _ _ (rotCube_isDomain hR _ _)
    (Set.image_mono (by
      have h := Set.vadd_set_mono (a := v) c.2
      simpa only [cube, ← vadd_vadd] using h)) B

end IntermittentField.Provider
