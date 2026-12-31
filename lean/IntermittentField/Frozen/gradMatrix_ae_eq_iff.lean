module

import IntermittentField.Provider.gradMatrix_ae_eq_iff
public import IntermittentField.Frozen.Defs.gradMatrix

/-! # `gradMatrix_ae_eq_iff`

Source: *The intermittent field*, `sections/01-statements.tex:36`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The characterization of `J_m` (`01-statements.tex:36`): up to a.e. equality on `□_m`, `J_m` is
the unique matrix field with `J_m ξ = ∇u_m[ξ]` for every `ξ`. -/
theorem gradMatrix_ae_eq_iff [NeZero d] {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d)
    (J : Vec d → Mat d) :
    J =ᵐ[volume.restrict (cube 0 m)] gradMatrix hν m ω ↔
      ∀ ξ, ∀ᵐ x ∂volume.restrict (cube 0 m), matVecMul (J x) ξ =
        solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField ν m ω)
          (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) ξ 0 x :=
  by exact IntermittentField.Provider.gradMatrix_ae_eq_iff hν m ω J

end

end IntermittentField
