module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import SpontaneousStochasticity.Shell.Actions
public import IntermittentField.Frozen.Defs.inviscidSolution
import IntermittentField.Inviscid.Cells.Scaling

/-! Proof of the theorem `IntermittentField.inviscidSolution_scaling`
(`sections/01-statements.tex:179-184`), from `Inviscid/Cells/Scaling.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem inviscidSolution_scaling (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ k : ℤ, MeasurePreserving (SpontaneousStochasticity.Shell.dilate γ k) M.P.toMeasure
        M.P.toMeasure) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m k : ℤ) (ξ : Vec d), ∀ y ∈ closure (cube 0 m),
        ((3 : ℝ) ^ k)⁻¹ * inviscidSolution (m + k) ξ ω ((3 : ℝ) ^ k • y) =
          inviscidSolution m ξ (SpontaneousStochasticity.Shell.dilate γ k ω) y := by
  have : NeZero d := ⟨by omega⟩
  exact IntermittentField.ivcells_scaling d hd cstar hcstar

end

end IntermittentField.Provider
