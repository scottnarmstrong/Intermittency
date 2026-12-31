module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import IntermittentField.Inviscid.Cells.Mean

/-! Proof of the theorem `IntermittentField.integral_inviscidCellMatrix`
(`sections/01-statements.tex:179-184`), from `Inviscid/Cells/Mean.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem integral_inviscidCellMatrix (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      C * Real.sqrt γ ≤ 1 / 4 ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℝ, |b - 1| ≤ C * Real.sqrt γ ∧ ∀ i j : Fin d,
        Integrable (fun ω ↦ inviscidCellMatrix 0 0 (-2) ω i j) M.P.toMeasure ∧
        ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂M.P.toMeasure = b * (1 : Mat d) i j := by
  have : NeZero d := ⟨by omega⟩
  exact IntermittentField.ivcells_mean d hd cstar hcstar

end

end IntermittentField.Provider
