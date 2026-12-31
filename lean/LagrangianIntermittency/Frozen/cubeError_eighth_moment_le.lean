module

import LagrangianIntermittency.Provider.cubeError_eighth_moment_le
public import IntermittentField.Frozen.Defs.cubeError

/-! # `cubeError_eighth_moment_le`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:470`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Lemma 4.1(d) (`01-statements.tex:470`): `E[ℰ(Q)^r]^{1/r} ≤ C √(rγ)` for `1 ≤ r ≤ c/γ`, if
`γ ≤ c`. -/
theorem cubeError_eighth_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ c →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (z : Vec d) (k : ℤ), k ≤ m → ∀ r : ℝ, 1 ≤ r → r ≤ c / γ →
      AEMeasurable (fun ω ↦ cubeError M m z k (1 / 8) ω) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ cubeError M m z k (1 / 8) ω) (ENNReal.ofReal r) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (r * γ)) :=
  by exact LagrangianIntermittency.Provider.cubeError_eighth_moment_le d hd cstar hcstar

end

end LagrangianIntermittency
