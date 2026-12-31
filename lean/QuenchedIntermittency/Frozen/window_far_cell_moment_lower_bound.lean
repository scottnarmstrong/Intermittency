module

import QuenchedIntermittency.Provider.window_far_cell_moment_lower_bound
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
public import QuenchedIntermittency.Frozen.Defs.lowFarRegion

/-! # `window_far_cell_moment_lower_bound`

Source: *Quenched intermittency*, `sections/04-window.tex:64-69`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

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
                  (lowFarRegion (l - 2) 0 uJ) ω ζ.1)) ^ (1 / p) :=
  by exact QuenchedIntermittency.Provider.window_far_cell_moment_lower_bound d hd cstar hcstar κ hκ

end QuenchedIntermittency
