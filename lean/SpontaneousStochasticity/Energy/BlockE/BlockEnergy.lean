module

public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Energy.BlockE.FullBlock
import SpontaneousStochasticity.Energy.BlockE.OmittedClosure

/-! # Uniform normalized energy for the three block fields -/

public section

namespace SpontaneousStochasticity.Energy

open MeasureTheory Interfaces.Energy
open scoped ENNReal

/-- The pointwise conclusion of `Interfaces.Energy.blockEnergyStmt` for every
supplied admissible regularity constant. The full-field branch uses its local depth. -/
theorem blockEnergyStmt_holds_admissible (d : ℕ) [NeZero d] (cstar Creg : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ cH K₁ : ℝ, Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K₁ := by
  obtain ⟨cH, KO, γO, hcH, hcH₁, hKO, hγO, hγO32, HO⟩ :=
    block_omitted_energy d hd cstar hcstar
  obtain ⟨γF, KF, hγF, _, hKF, HF⟩ :=
    block_full_energy_of_admissible d cstar Creg hcstar hreg
  let K := max KO KF
  refine ⟨cH, K, hcH, hcH₁, hKO.trans_le (le_max_left _ _),
    min γO γF, lt_min hγO hγF, (min_le_left _ _).trans hγO32, ?_⟩
  intro γ hγ hsmall P hP ν m c1 h0 hact h σ κ hκ e he z r hrm hrh F Ft hF hFt Q D Dstar
  have hact₁ : IsActiveEnergyBlock γ cstar ν 1 m c1 h0 :=
    ⟨hact.1, hact.2.1, hact.2.2.1.trans hcH₁, hact.2.2.2⟩
  have hγO' : γ ≤ γO := hsmall.trans (min_le_left _ _)
  have hγF' : γ ≤ γF := hsmall.trans (min_le_right _ _)
  simp only [blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
  rcases hκ with rfl | rfl | rfl
  · obtain ⟨hD, hDt, hb⟩ := HO hγ hγO' P hP ν m c1 h0 hact e he z r hrm hrh F Ft hF hFt
    exact ⟨hD, hDt, hb.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  · obtain ⟨hD, hDt, hb⟩ := HF γ hγ hγF' P hP ν m c1 h0 hact₁ false e he z r hrm hrh F Ft hF hFt
    exact ⟨hD, hDt, hb.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  · obtain ⟨hD, hDt, hb⟩ := HF γ hγ hγF' P hP ν m c1 h0 hact₁ true e he z r hrm hrh F Ft hF hFt
    exact ⟨hD, hDt, hb.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

end SpontaneousStochasticity.Energy
