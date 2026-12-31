module

public import SpontaneousStochasticity.Interfaces.Smoothrate

/-! # The common smoothing bound at unit discount -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Interfaces.Smoothrate

/-- The smoothing interface uses the same bound at positive viscosity and at zero.
This definitional characterization is unconditional. -/
theorem smoothingStmt_cond : smoothingStmt := by
  intro d hd gamma hg j M Q R
  rfl

end SpontaneousStochasticity.Smoothrate
