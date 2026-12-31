module

public import SpontaneousStochasticity.Interfaces.Omit
import SpontaneousStochasticity.Omit.Diffusivity
import SpontaneousStochasticity.Omit.Omission
import SpontaneousStochasticity.Omit.Widths

/-! # Unconditional omission widths and estimates -/

public section

namespace SpontaneousStochasticity.Omit

/-- Unconditional form of the estimate used in `e.block.widths` (admissible). -/
theorem blockWidthsAdmissibleStmt_holds : Interfaces.Omit.blockWidthsAdmissibleStmt :=
  blockWidthsAdmissibleStmt_cond

/-- Unconditional form of the estimate used in `e.block.widths`. -/
theorem blockWidthsStmt_holds : Interfaces.Omit.blockWidthsStmt :=
  blockWidthsStmt_cond

/-- Unconditional form of the estimate used in `e.omission.diffusivity`. -/
theorem omissionDiffusivityStmt_holds : Interfaces.Omit.omissionDiffusivityStmt :=
  omissionDiffusivityStmt_cond

/-- Unconditional form of the estimate used in `e.omission.pairing`. -/
theorem omissionPairingStmt_holds : Interfaces.Omit.omissionPairingStmt :=
  omissionPairingStmt_cond

/-- Unconditional form of the estimate used in `l.omission`. -/
theorem omissionStmt_holds : Interfaces.Omit.omissionStmt :=
  omissionStmt_cond

end SpontaneousStochasticity.Omit
