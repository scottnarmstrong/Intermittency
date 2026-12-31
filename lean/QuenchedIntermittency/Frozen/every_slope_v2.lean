module

import QuenchedIntermittency.Provider.every_slope_v2
public import AnomalousScaling.Frozen.Defs.blockLength
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.dissipationExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg

/-! # `every_slope_v2`

Source: *Quenched intermittency*, `sections/01-statements.tex:138-144,200-216`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency

noncomputable section

/-- Corollary 3.8 (every slope, `01-statements.tex:200–216`), parts (a)–(c), for a law with (AN) or with a Gaussian
component of some strength `c_G > 0`, at `m = 0`, `ν = 0`, with the nested thresholds `0 < γ_q ≤ γ_B ≤ γ_A` and one
`c_♭`. (a) For `γ ≤ γ_q`: `2 ≤ p_♭`, and almost surely the two limits (e.exponents) hold for all real `p ∈ [2, p_♭]`,
`q ∈ [1, p_♭/2]` and every unit `ξ`. (b) For `γ ≤ γ_B`: almost surely, for every unit `ξ` and real `p ≥ 2`,
(e.every.two). (c) For `γ ≤ γ_A` and every open cube `Q ⊆ A_*` (a sup-norm ball): both events of (e.every.tail) are
null measurable and their probabilities tend to `0` as `ε ↓ 0`. An energy measure exists, and (a), (c) hold for every
energy measure. This is `exponents_every_slope`, `rate_two_every_slope` and `tendsto_prob_degenerate` in one
statement. -/
theorem every_slope_v2 (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧
    ∀ (κ : ℝ), 2 / 3 < κ ∧ κ < 1 →
    ∃ γB γq cflat : ℝ, 0 < γq ∧ γq ≤ γB ∧ γB ≤ γA ∧ 0 < cflat ∧ cflat ≤ 1 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      (γ ≤ γq → 2 ≤ pflat) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      (∃ μ, IsEnergyMeasure M 0 μ) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (γ ≤ γq →
        ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent M p x)
          (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent M q x),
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
              (𝓝 (dissipationExponent M q (hμ q hq hq') : EReal))) ∧
      (γ ≤ γB →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ p : ℝ, 2 ≤ p →
          Tendsto (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg 2 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (γ : EReal)) ∧
          ((p * γ / 2 : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) ∧
      (∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ cube 0 (-2) →
        let E₁ : ℝ → Set (ℤ → ShellField d) := fun ε ↦
          {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
            vecDot ξ (matVecMul (μ ω (Metric.ball c r)) ξ) < ε}
        let E₂ : ℝ → Set (ℤ → ShellField d) := fun ε ↦
          {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
            Real.sqrt (⨍ x in Metric.ball c r, (inviscidSolution 0 ξ ω x -
              ⨍ y in Metric.ball c r, inviscidSolution 0 ξ ω y) ^ 2) < ε}
        (∀ ε : ℝ, NullMeasurableSet (E₁ ε) M.P.toMeasure ∧
          NullMeasurableSet (E₂ ε) M.P.toMeasure) ∧
        Tendsto (fun ε : ℝ ↦ M.P.toMeasure (E₁ ε)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε : ℝ ↦ M.P.toMeasure (E₂ ε)) (𝓝[>] 0) (𝓝 0)) :=
  by exact QuenchedIntermittency.Provider.every_slope_v2 d hd cstar hcstar


end

end QuenchedIntermittency
