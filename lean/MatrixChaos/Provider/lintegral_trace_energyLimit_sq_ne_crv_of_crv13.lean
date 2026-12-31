module

public import MatrixChaos.Frozen.Defs.CRV13Thm1
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsCRVData
public import MatrixChaos.Frozen.Defs.IsCRVField
public import MatrixChaos.Frozen.Defs.crvMass
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Comparisons.CRV.Moments

/-! # Proof of `lintegral_trace_energyLimit_sq_ne_crv_of_crv13`

Source: `sections/11-pf-comparisons.tex:59`. By the first clause of `CRV13Thm1` at `A = B(0, ℓ)`
every limit of `E tr(μ^ε(B_ℓ)²)` is `m₂(B_ℓ)`; by the second clause and
`eventually_lintegral_trace_energyLimit_sq_ne`, `E tr(𝓜_∞(B_ℓ)²) ≠ m₂(B_ℓ)` for small `ℓ`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

universe v

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

theorem lintegral_trace_energyLimit_sq_ne_crv_of_crv13 (h : External.CRV13Thm1.{v})
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {θ gstar L : ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hcrv : IsCRVData θ gstar L K Keps)
    (hg : gstar < d) :
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ),
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Xε : ℝ → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        (∀ ε ∈ Set.Ioo 0 L, IsCRVField P' (Xε ε) θ (Keps ε)) → ∀ m : ℝ≥0,
        Tendsto (fun ε => ∫⁻ ω', ENNReal.ofReal
            ((crvMass P' (Xε ε) (Metric.ball 0 ℓ) ω' ^ 2).trace) ∂P') (𝓝[>] 0) (𝓝 m) →
        ∫⁻ ω, ENNReal.ofReal
          ((symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace) ∂P ≠ m := by
  obtain ⟨m₂, hconv, C, hC, hasymp⟩ := h d hd θ gstar L K Keps hcrv hg
  filter_upwards [Comparisons.eventually_lintegral_trace_energyLimit_sq_ne hd hS hΩ hk₀ hX hβ hν
    hC hcrv.gstar_pos (m := fun ℓ => m₂ (Metric.ball 0 ℓ)) hasymp] with ℓ hℓ
  intro Ω' _ P' _ Xε hXε m hm
  have := tendsto_nhds_unique hm (hconv _ Metric.isBounded_ball measurableSet_ball Ω' P' Xε hXε)
  rw [ENNReal.coe_inj] at this
  rw [this]
  exact hℓ

end MatrixChaos.Provider
