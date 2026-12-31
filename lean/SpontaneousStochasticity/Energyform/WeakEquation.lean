module

public import SpontaneousStochasticity.Interfaces.Energyform

/-! # The whole-space weak resolvent equation -/

public section

namespace SpontaneousStochasticity.Energyform

open Interfaces.Energyform

/-- For a function with the prescribed weak gradient, the remaining condition
in the whole-space resolvent predicate is the compact smooth test equation. -/
theorem dissWeakResolventStmt_cond : dissWeakResolventStmt := by
  intro d hd gamma hg j nu lam hlam f u Du hDu
  exact ⟨And.right, fun h => ⟨hDu, h⟩⟩

end SpontaneousStochasticity.Energyform
