module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw

import QuenchedIntermittency.Bridge.B2B.GoodEvent
import QuenchedIntermittency.Zero.Dissipation.Main

/-! Proof of `dissipation_ge_cell_matrix_sq`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Provider

/-- Lemma 8.1. Dissipation controls the square of the cell gradient simultaneously in all cells
of the central ninth and all slopes, on an event of the stated probability. -/
theorem dissipation_ge_cell_matrix_sq (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c C γq : ℝ, 0 < c ∧ 0 < C ∧ 0 < γq ∧ γq ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γq →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ N : ℤ, 2 ≤ N → ∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧
          ENNReal.ofReal (1 - C * Real.exp (-(N : ℝ))) ≤ M.P.toMeasure G ∧
          ∀ ω ∈ G, ∀ y ∈ cellIndex d (-N) (-2), ∀ ξ : Vec d,
            let Q := cube (latticePt (-N) y) (-N)
            c * (((N : ℝ) + 3) ^ (-(12 : ℝ)) * (3 : ℝ) ^ (-(γ * N))) *
                vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 Q ω) ξ) ^ 2 ≤
              vecDot ξ (matVecMul (energyTensor M 0 Q ω) ξ) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γq, c, C, hγq, hc, hC, H⟩ := qidiss_zero_diss d hd cstar hcstar
  refine ⟨c, C, min γq (1 / 256), hc, hC, lt_min hγq (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hγq' M hM hrot N hN
  obtain ⟨G, hG, H⟩ := H γ hγ (hγq'.trans (min_le_left _ _)) M hM hrot N hN
  obtain ⟨G', hG', hP, hsub⟩ :=
    Bridge.B2B.exists_measurable_good_event_of_bad_le M.P.toMeasure (by positivity) hG
  exact ⟨G', hG', hP, fun ω hω ↦ H ω (not_not.mp (hsub hω))⟩

end QuenchedIntermittency.Provider
