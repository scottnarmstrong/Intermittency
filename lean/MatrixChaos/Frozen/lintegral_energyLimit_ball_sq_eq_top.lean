module

import MatrixChaos.Provider.lintegral_energyLimit_ball_sq_eq_top
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `lintegral_energyLimit_ball_sq_eq_top`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:517-523`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 5.4(iv), second clause: in the setting of Theorem 4.5 with (K2), if
`d ≤ a_E < 2d`, then `E[(e · 𝓜_∞(B(0, ℓ)) e)²] = ∞` for every `ℓ > 0` and `e ∈ S^{d-1}`. (The third
clause, `𝓜_∞ = 0` if `a_E ≥ 2d`, is `ae_energyLimit_eq_zero`.) -/
theorem lintegral_energyLimit_ball_sq_eq_top (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (haE : (d : ℝ) ≤ energyExponent d σS2 β) (haE' : energyExponent d σS2 β < 2 * d)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫⁻ ω, ENNReal.ofReal
      ((e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2) ∂P = ⊤ :=
  by exact MatrixChaos.Provider.lintegral_energyLimit_ball_sq_eq_top hd hS hΩ hk₀ hX hβ haE haE' hν he hℓ

end MatrixChaos
