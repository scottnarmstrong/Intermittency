module

public import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Tight.SmallViscosity
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.CompactModulus

/-! # Almost-sure tightness given the closed-cube event -/

public section

namespace SpontaneousStochasticity.Tight

open Filter MeasureTheory Set
open Interfaces Interfaces.Tight
open scoped ENNReal

/-- On a supplied full closed-cube event, the signed viscous path laws are
almost surely tight from all compact sets. The hypothesis is the statement of `p.closed.cube` (exit
transform). -/
theorem tightness_ae_of_closed_cube_event_cond
    (h_exit : Closed.closedCubeExitTransformStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ g₀ : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g₀.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
          ∀ cc : Set (ShellSequence d),
            (letI : NeZero d := ⟨by omega⟩
             Closed.isClosedCubeEvent hd ⟨hg.1, hg.2.trans g₀.2.2⟩ P cc) →
              ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d gamma,
                ∀ negative : Bool,
                  viscousTightFromCompacts hd ⟨hg.1, hg.2.trans g₀.2.2⟩
                    (if negative then Gauge.negateOmegaReg ⟨j, hj⟩ else ⟨j, hj⟩) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g₀, hsmall⟩ := tight_small_viscosity_of_closed_cube_event_cond h_exit d hd cstar hcstar
  refine ⟨g₀, ?_⟩
  intro gamma hg P hP cc hcc
  obtain ⟨c, hc, hA⟩ := hsmall gamma hg
  obtain ⟨A, hAcc, hcube⟩ := hA P hP cc hcc
  obtain ⟨hΩ, hΩ₁⟩ := omegaTightStmt_cond P cc hcc.1 hcc.2.1 c hc A (by
    intro m n hmn z hz
    obtain ⟨hAm, hAp, _⟩ := hcube m n hmn z hz
    refine ⟨hAm, ?_⟩
    rw [prob_compl_eq_one_sub hAm]
    exact tsub_le_iff_tsub_le.mp hAp)
  filter_upwards [(mem_ae_iff_prob_eq_one hΩ).mpr hΩ₁] with j hj
  have hreg := hcc.2.2.1 hj.1.1
  exact ⟨hreg, tightness_on_omega_tight hd _ P cc hcc c hc A hcube ⟨j, hreg⟩ hj⟩

end SpontaneousStochasticity.Tight
