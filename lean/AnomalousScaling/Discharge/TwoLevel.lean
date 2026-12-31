module

public import AnomalousScaling.Interfaces.TwoLevel
import AnomalousScaling.TwoLevel.A2.Main
import AnomalousScaling.TwoLevel.C.Main

/-! # Unconditional two-level estimate, part (c)

Part (a) is `AnomalousScaling.TwoLevel.two_level_a`; this applies it to the conditional derivation of part (c). -/

public section

namespace AnomalousScaling.TwoLevel

/-- Two-level estimate, part (c). -/
theorem two_level_c : AnomalousScaling.Interfaces.TwoLevelCStmt := two_level_c_of_if two_level_a

end AnomalousScaling.TwoLevel
