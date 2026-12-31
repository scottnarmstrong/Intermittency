module

public import SpontaneousStochasticity.Reinsert.Close.FirstFluxIdentity
import SpontaneousStochasticity.Blocksetup.ContractionEnergy
import SpontaneousStochasticity.Energy.FluxSquare

/-! # Square integrability of the three fluxes used by reinsertion -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open scoped ENNReal

/-- At every eligible block, the fixed-viscosity true fluxes of the
three stationary potentials are in L². The order-64 energy is taken
with the supplied admissible regularity constant. -/
theorem exists_reinsertion_true_flux_integrable (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (s : Option Bool) (F : ShellGradientL2 P),
      IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e F →
    MemLp (shellSkewFlux ν.1 (reinsertionBlockSkew m h h₀ s)
      (fun ω => HilbertVec.ofVec e + F ω)) 2 P.toMeasure := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨g₀, hg₀, h32, _, _, HE⟩ :=
    SpontaneousStochasticity.Blocksetup.contractionEnergyStmt_cond d cstar hd hcstar K1 cH henergy Creg hreg
  refine ⟨g₀, hg₀, h32, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h e he s F hF
  let κ := reinsertionBlockSkew (d := d) m h h₀ s
  have hh₀ := hb.2.2.2.2.1
  have hh₀h := hb.2.2.2.2.2
  change 4 * h₀ ≤ h at hh₀h
  have hκstat := reinsertion_block_skew_class hP m h h₀ (by omega) (by omega) s
  have hκmem : κ ∈ Energy.blockSkewChoices d m h h₀ := by
    simp only [Common.blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases s with _ | (_ | _)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  let σ := effectiveDiffusivity P hP m ν
  obtain ⟨hD, _⟩ := HE γ hγ hr P hP ν m c1 h₀ hb κ hκmem false e he 0 (m : ℝ) le_rfl
    (by exact_mod_cast (show m ≤ m + h by omega)) F hF
  rw [Real.rpow_intCast] at hD
  exact Energy.block_true_flux_memLp_two hP hκstat ν.1 σ ν.2 σ.2 e F m hD

end SpontaneousStochasticity.Reinsert
