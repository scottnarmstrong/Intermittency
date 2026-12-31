module

import MatrixChaos.Provider.energyLimit_ball_moment_bounds
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `energyLimit_ball_moment_bounds`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:517-523`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 5.4(iv), (e.cmp.ball): in the setting of Theorem 4.5 with (K2) (and `κ₀ = 1`), if
`a_E < d` there are `0 < c₁ ≤ C₁ < ∞`, depending only on `(d, 𝖢, β, k₀)`, such that for every
`e ∈ S^{d-1}` and `ℓ ∈ (0, 1/2)`, with `B_ℓ := B(0, ℓ)`,
`c₁ ℓ^{2d - a_E} ≤ E[(e · 𝓜_∞(B_ℓ) e)²] ≤ E[tr(𝓜_∞(B_ℓ)²)] ≤ C₁ ℓ^{2d - a_E}`. -/
theorem energyLimit_ball_moment_bounds (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) {β : ℝ} (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (haE : energyExponent d σS2 β < d) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsEnergyLimit hX β ν dens →
      ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 → ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 / 2 →
        Integrable (fun ω =>
          (e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2) P ∧
        Integrable (fun ω =>
          (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace) P ∧
        c₁ * ℓ ^ (2 * d - energyExponent d σS2 β) ≤
          ∫ ω, (e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2 ∂P ∧
        ∫ ω, (e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2 ∂P ≤
          ∫ ω, (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace ∂P ∧
        ∫ ω, (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace ∂P ≤
          C₁ * ℓ ^ (2 * d - energyExponent d σS2 β) :=
  by exact MatrixChaos.Provider.energyLimit_ball_moment_bounds hd hS hΩ hβ k₀ haE

end MatrixChaos
