module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.gradMatrix

/-! # `energyTensor`

Source: *The intermittent field*, `sections/01-statements.tex:31-54`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The energy tensor `𝕐_Q = (ν/σ̄_m) ⨍_Q J_mᵗ J_m` of a cube `Q ⊆ □_m` (equation (2.5),
`e.cells.Y`, `01-statements.tex:43`); `ν = M.nu`. -/
@[expose] def energyTensor (M : ABKModel d) (m : ℤ) (Q : Set (Vec d)) (ω : ℤ → ShellField d) : Mat d :=
  haveI := neZero_of_model M
  (M.nu / sigmaBar M m) •
    volumeAverageMat Q fun x ↦ (gradMatrix M.nu_pos m ω x).transpose * gradMatrix M.nu_pos m ω x

end

end IntermittentField
