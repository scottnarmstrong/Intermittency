module

import LagrangianIntermittency.Provider.dissipation_cube_le
public import IntermittentField.Frozen.Defs.cubeError
public import LagrangianIntermittency.Frozen.Defs.dissipation

/-! # `dissipation_cube_le`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:469`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Lemma 4.1(c) (`01-statements.tex:469`): `D_{□_m}[ξ] ≤ σ̄_m (1 + √2 ℰ(□_m))²`. -/
theorem dissipation_cube_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (m : ℤ) (ξ : Vec d)
    (hξ : Book.Ch02.vecNorm ξ = 1) (ω : ℤ → ShellField d) :
    dissipation M m (cube 0 m) ξ ω ≤
      sigmaBar M m * (1 + Real.sqrt 2 * cubeError M m 0 m (1 / 8) ω) ^ 2 :=
  by exact LagrangianIntermittency.Provider.dissipation_cube_le d hd cstar hcstar γ M hM hRot m ξ hξ ω

end

end LagrangianIntermittency
