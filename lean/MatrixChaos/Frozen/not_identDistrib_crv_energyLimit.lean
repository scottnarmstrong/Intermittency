module

import MatrixChaos.Provider.not_identDistrib_crv_energyLimit
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsCRVData
public import MatrixChaos.Frozen.Defs.IsCRVField
public import MatrixChaos.Frozen.Defs.crvMass
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.TendstoInL2

/-! # `not_identDistrib_crv_energyLimit`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:523`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 5.4(iv), last sentence, second part: in the setting of
`lintegral_trace_energyLimit_sq_ne_crv`, for all sufficiently small `ℓ > 0`, if for some joint law
of the fields `X^ε`, `0 < ε < L`, the matrix `μ^ε(B_ℓ)` converges in `L²(P)` as `ε → 0`, its limit
does not have the law of `𝓜_∞(B_ℓ)`. -/
theorem not_identDistrib_crv_energyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {θ gstar L : ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hcrv : IsCRVData θ gstar L K Keps)
    (hg : gstar < d) :
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ),
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Xε : ℝ → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        (∀ ε ∈ Set.Ioo 0 L, IsCRVField P' (Xε ε) θ (Keps ε)) →
      ∀ μ : Ω' → Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P' (fun ε => crvMass P' (Xε ε) (Metric.ball 0 ℓ)) (𝓝[>] 0) μ →
        ¬ IdentDistrib μ (fun ω => symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ)) P' P :=
  by exact MatrixChaos.Provider.not_identDistrib_crv_energyLimit hd hS hΩ hk₀ hX hβ hν hcrv hg

end MatrixChaos
