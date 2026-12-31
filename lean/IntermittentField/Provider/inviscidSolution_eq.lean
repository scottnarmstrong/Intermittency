module

public import IntermittentField.Frozen.Defs.inviscidSolution
import IntermittentField.Frozen.isInviscidLimit_unique

/-! Proof of the theorem `IntermittentField.inviscidSolution_eq` (`sections/01-statements.tex:172-177`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

variable {d : ℕ}

theorem inviscidSolution_eq [NeZero d] {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d}
    {u : Vec d → ℝ} (hu : IsInviscidLimit m ξ ω u) : inviscidSolution m ξ ω = u := by
  have h : ∃! u, IsInviscidLimit m ξ ω u := ⟨u, hu, fun v hv ↦ isInviscidLimit_unique hv hu⟩
  unfold inviscidSolution
  split
  next h' => exact isInviscidLimit_unique (Classical.choose_spec h').1 hu
  next h' => exact absurd h h'

end IntermittentField.Provider
