module

import IntermittentField.Provider.isInviscidLimit_unique
public import IntermittentField.Frozen.Defs.IsInviscidLimit

/-! # `isInviscidLimit_unique`

Source: *The intermittent field*, `sections/01-statements.tex:172-177`. -/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Uniqueness of the inviscid limit at one realization (deterministic: two continuous functions
equal to `ℓ_ξ` off `□_m` at essential-sup distance zero on `□_m` agree). -/
theorem isInviscidLimit_unique [NeZero d] {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d}
    {u v : Vec d → ℝ} (hu : IsInviscidLimit m ξ ω u) (hv : IsInviscidLimit m ξ ω v) : u = v :=
  by exact IntermittentField.Provider.isInviscidLimit_unique hu hv

end

end IntermittentField
