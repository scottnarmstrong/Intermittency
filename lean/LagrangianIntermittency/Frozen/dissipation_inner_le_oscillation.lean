module

import LagrangianIntermittency.Provider.dissipation_inner_le_oscillation
public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.localComparison_caccioppoli

/-! # `dissipation_inner_le_oscillation`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:468`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Lemma 4.1(b) (`01-statements.tex:468`): Caccioppoli. -/
theorem dissipation_inner_le_oscillation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (z : Vec d) (k : ℤ), k ≤ m → ∀ (ω : ℤ → ShellField d) (u : H1Function (cube z k)),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z k) u 0 →
      haveI : NeZero d := ⟨by omega⟩
      M.nu * volumeAverage (cube z (k - 2)) (fun x ↦ vecNormSq (u.grad x)) ≤
        C * sigmaBar M k * (1 + cubeError M m z k (1 / 8) ω) ^ 4 *
          cubeOscillation (cube z k) k u.toFun ^ 2 :=
  by exact LagrangianIntermittency.Provider.dissipation_inner_le_oscillation d hd cstar hcstar

end

end LagrangianIntermittency
