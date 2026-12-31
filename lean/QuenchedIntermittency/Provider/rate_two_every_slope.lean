module

import QuenchedIntermittency.Flat.Every.RateTwo
import QuenchedIntermittency.Frozen.no_flat_zones
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg

/-! Proof of `QuenchedIntermittency.rate_two_every_slope`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Corollary 3.8(b) (`01-statements.tex:203–208`): under (AN), for `γ ≤ γ_B`, almost surely, for
every unit `ξ` and every real `p ≥ 2`, `N⁻¹ log₃ X_{0,−N}(2;ξ) → γ` and
`liminf_N N⁻¹ log₃ X_{0,−N}(p;ξ) ≥ pγ/2` (`m = 0`, `ν = 0`). -/
theorem rate_two_every_slope (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ p : ℝ, 2 ≤ p →
        Tendsto (fun k : ℕ ↦
            ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg 2 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (γ : EReal)) ∧
        ((p * γ / 2 : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop :=
  by
    exact qievery_rate_two_every_slope_of d hd cstar hcstar κ hκ
      (no_flat_zones d hd cstar hcstar)

end

end QuenchedIntermittency.Provider
