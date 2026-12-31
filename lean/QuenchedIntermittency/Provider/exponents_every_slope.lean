module

import QuenchedIntermittency.Flat.Every.ExponentsEvery
import QuenchedIntermittency.Frozen.inviscidExponents_wellDefined
import QuenchedIntermittency.Frozen.lower_bound_interior
import QuenchedIntermittency.Lower.Ninth.Main
import QuenchedIntermittency.Zero.Limits.Main
import QuenchedIntermittency.Frozen.no_flat_zones
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.dissipationExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg

/-! Proof of `QuenchedIntermittency.exponents_every_slope`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Corollary 3.8(a) (every slope, `01-statements.tex:202`): under (AN), for `γ ≤ γ_q`, almost
surely the two limits (e.exponents) hold for all real `p ∈ [2, p_♭]`, `q ∈ [1, p_♭/2]` and every
unit `ξ` (`m = 0`, `ν = 0`). `γ_q`, `c_♭` as in Theorem 3.3 (existential constants of this
statement); the leading `∃!` witnesses `hξ`, `hμ` as there. -/
theorem exponents_every_slope (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γq cflat : ℝ, 0 < γq ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γq →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent M p x)
        (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent M q x),
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
          (hq' : q ≤ pflat / 2),
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          Tendsto (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 (inviscidExponent M p (hξ p hp hp') : EReal)) ∧
          Tendsto (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦
                vecDot ξ (matVecMul
                  (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ))
                      (-((k : ℤ) + 2)))).toReal)⁻¹ •
                    μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ) ^ q)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 (dissipationExponent M q (hμ q hq hq') : EReal)) :=
  by
    exact qievery_exponents_every_slope_of d hd cstar hcstar κ hκ
      (qizero_exponents_one_realization_of_ninth d hd cstar hcstar κ hκ
        (inviscidExponents_wellDefined d hd cstar hcstar κ hκ)
        (qininth_lower_bound_ninth_of_interior d hd cstar hcstar κ hκ
          (lower_bound_interior d hd cstar hcstar κ hκ)))
      (no_flat_zones d hd cstar hcstar)

end

end QuenchedIntermittency.Provider
