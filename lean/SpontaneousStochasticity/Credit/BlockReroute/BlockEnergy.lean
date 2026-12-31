module

public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Energy.BlockE.BlockEnergy
import SpontaneousStochasticity.CutoffRegularity.Regularity

/-! # Block energy from the cutoff regularity constant -/

public section

namespace SpontaneousStochasticity.Energy

/-- Uniform block energy using the regularity constant supplied by cutoff regularity. -/
theorem blockEnergyStmt_holds_routed : Interfaces.Energy.blockEnergyStmt := by
  intro d cstar hd hcstar
  let : NeZero d := ⟨by omega⟩
  obtain ⟨kR, C1R, Creg, gammaR, hregular⟩ :=
    CutoffRegularity.cutoff_regularity d cstar hcstar
  exact blockEnergyStmt_holds_admissible d cstar Creg hd hcstar ⟨kR, C1R, gammaR, hregular⟩

end SpontaneousStochasticity.Energy
