module

import LagrangianIntermittency.Provider.sigmaBar_mul_mean_grad_sq_le
public import IntermittentField.Frozen.Defs.cubeError

/-! # `sigmaBar_mul_mean_grad_sq_le`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:467`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Lemma 4.1(a) (`01-statements.tex:467`): the energy bounds the square of the mean gradient. -/
theorem sigmaBar_mul_mean_grad_sq_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (m : ℤ) (z : Vec d) (k : ℤ)
    (hkm : k ≤ m) (ω : ℤ → ShellField d) (u : H1Function (cube z k))
    (hu : IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z k) u 0) :
    haveI : NeZero d := ⟨by omega⟩
    let E := cubeError M m z k (1 / 8) ω
    sigmaBar M k * vecNormSq (volumeAverageVec (cube z k) u.grad) ≤
      (1 + Real.sqrt 2 * E + 2 * E ^ 2) *
        (M.nu * volumeAverage (cube z k) fun x ↦ vecNormSq (u.grad x)) :=
  by exact LagrangianIntermittency.Provider.sigmaBar_mul_mean_grad_sq_le d hd cstar hcstar γ M hM hRot m z k hkm ω u hu

end

end LagrangianIntermittency
