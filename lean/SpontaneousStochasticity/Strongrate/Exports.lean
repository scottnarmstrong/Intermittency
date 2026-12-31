module

public import SpontaneousStochasticity.Interfaces.Strongrate
import SpontaneousStochasticity.Strongrate.HolderMoments
import SpontaneousStochasticity.Strongrate.SignedPairing
import SpontaneousStochasticity.Strongrate.StrongRate

/-! # Unconditional forms of the statements on the Hölder moments and the strong rate -/

public section

namespace SpontaneousStochasticity.Strongrate

/-- A common closed-cube Hölder majorant for both signs with a finite moment of order `8 * d`. -/
theorem holderMomentsStmt_holds : Interfaces.Strongrate.holderMomentsStmt := holderMomentsStmt_cond

/-- The annealed pairing rate for both signs at each admissible exponent. -/
theorem strongRateSignedPairingStmt_holds : Interfaces.Strongrate.strongRateSignedPairingStmt := strongRateSignedPairingStmt_cond

/-- The annealed strong rate for iterated killed resolvents at each admissible exponent. -/
theorem strongRateStmt_holds : Interfaces.Strongrate.strongRateStmt := strongRateStmt_cond

end SpontaneousStochasticity.Strongrate
