module

import MatrixChaos.Provider.not_identDistrib_crv_energyLimit_of_crv13
public import MatrixChaos.Frozen.Defs.CRV13Thm1
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsCRVData
public import MatrixChaos.Frozen.Defs.IsCRVField
public import MatrixChaos.Frozen.Defs.crvMass
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.TendstoInL2

/-! # Conditional statement: `not_identDistrib_crv_energyLimit_of_crv13`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:523`. Conditional: the statement of
`MatrixChaos.not_identDistrib_crv_energyLimit` with the external input `MatrixChaos.External.CRV13Thm1`
([CRV13, Theorem 1]; Theorem 5.3) added as the first hypothesis. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

universe v

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

theorem not_identDistrib_crv_energyLimit_of_crv13 (h : External.CRV13Thm1.{v})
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
        (∀ ε ∈ Set.Ioo 0 L, IsCRVField P' (Xε ε) θ (Keps ε)) →
      ∀ μ : Ω' → Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P' (fun ε => crvMass P' (Xε ε) (Metric.ball 0 ℓ)) (𝓝[>] 0) μ →
        ¬ IdentDistrib μ (fun ω => symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ)) P' P :=
  by exact MatrixChaos.Provider.not_identDistrib_crv_energyLimit_of_crv13 h hd hS hΩ hk₀ hX hβ hν hcrv hg

end MatrixChaos
