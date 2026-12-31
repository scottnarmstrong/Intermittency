module

public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.sphereProb

/-! # `pointwiseGradMoment`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:280-288`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `G_p(m) = E ∫ ⨍_{□_{m−2}} |∇u_m[ξ]|^p dx dσ(ξ)` (`01-statements.tex:285`, `e.G`), in `ℝ≥0∞`. -/
@[expose] def pointwiseGradMoment (M : ABKModel d) (p : ℝ) (m : ℤ) : ℝ≥0∞ :=
  haveI := neZero_of_model M
  ∫⁻ ω, (∫⁻ ξ, (volume (cube (0 : Vec d) (m - 2)))⁻¹ * (∫⁻ x in cube 0 (m - 2),
    ENNReal.ofReal (Book.Ch02.vecNorm (solutionGrad (cube 0 m) (cube_isDomain 0 m)
      (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1)
      (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) 0 x) ^ p)) ∂sphereProb d) ∂M.P.toMeasure

end

end LagrangianIntermittency
