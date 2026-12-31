module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
public import QuenchedIntermittency.Frozen.Defs.lowFarRegion

import QuenchedIntermittency.Bridge.B2B.GoodEvent
import QuenchedIntermittency.Window.Lower.Main.Main
import AnomalousScaling.TwoLevel.Window.Objects

/-! Proof of `window_far_cell_moment_lower_bound`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Provider

/-- Proposition 6.3. A lower bound for the far-cell average in one window, uniform in the slope. -/
theorem window_far_cell_moment_lower_bound (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C₆ cwin cflat : ℝ, 10 ≤ C₆ ∧ 0 < cwin ∧ cwin ≤ 1 ∧ 0 < cflat ∧ cflat ≤ 1 ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∀ γflat : ℝ, 0 < γflat →
      ∃ γwin : ℝ, 0 < γwin ∧ γwin ≤ γflat ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γwin →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let h := blockLength κ γ
      32 ≤ h →
      ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (h : ℝ) →
      let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
      ∀ l : ℤ, n + 2 + kin ≤ l → ∀ (hl : n + 2 ≤ l)
        (uJ : Fin d → ℤ), uJ ∈ cellIndex d (l - 7) (l - 2) →
        ∀ e' : Vec d, vecNorm e' = 1 →
          ∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧
            ENNReal.ofReal (1 - 1 / 500) ≤ M.P.toMeasure G ∧
            ∀ ω ∈ G, ENNReal.ofReal cwin * (structureFn M e' p l n hl) ^ (1 / p) ≤
              ⨅ ζ : {ζ : Vec d // vecNorm ζ = 1},
                (ENNReal.ofReal (lowCellMoment M.nu_pos l 0 n p
                  (lowFarRegion (l - 2) 0 uJ) ω ζ.1)) ^ (1 / p) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C₆, cwin, cflat, hC₆, hcwin, hcwin1, hcflat, hcflat1, H⟩ :=
    Window.qiwinlowB_window d hd cstar hcstar κ hκ
  refine ⟨C₆, cwin, cflat, hC₆, hcwin, hcwin1, hcflat, hcflat1, fun Cmol hCmol γflat hγflat ↦ ?_⟩
  obtain ⟨δ, hδ, _, H⟩ := H Cmol hCmol
  refine ⟨min γflat δ, lt_min hγflat hδ, min_le_left _ _, ?_⟩
  intro γ hγ hγwin M hM hrot h _ p hp hpmax n hmol kin l hlkin hl uJ _ e' he'
  have Hbad := H γ hγ (hγwin.trans (min_le_right _ _)) M hM hrot p hp hpmax n hmol e' he'
    (l - 2) (by change n + kin ≤ l - 2; omega) (by omega) uJ
  simp only [show l - 2 + 2 = l by omega, AnomalousScaling.TwoLevel.latticePt_zero] at Hbad
  obtain ⟨G, hG, hPG, hGsub⟩ :=
    Bridge.B2B.exists_measurable_good_event_of_bad_le M.P.toMeasure (by norm_num : (0 : ℝ) ≤ 1 / 500) Hbad
  refine ⟨G, hG, hPG, fun ω hωG ↦ ?_⟩
  have hω := hGsub hωG
  change ¬ ¬ _ at hω
  have hall := not_not.mp hω
  change ENNReal.ofReal cwin * (structureFn M e' p l n hl) ^ (1 / p) ≤ _
  refine le_iInf fun ζ ↦ ?_
  have hpow := ENNReal.rpow_le_rpow (hall ζ.1 ζ.2) (by positivity : 0 ≤ (1 : ℝ) / p)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hcwin.le (by positivity : 0 ≤ p),
    ← ENNReal.rpow_mul, mul_one_div_cancel (by positivity : p ≠ 0), ENNReal.rpow_one] at hpow

end QuenchedIntermittency.Provider
