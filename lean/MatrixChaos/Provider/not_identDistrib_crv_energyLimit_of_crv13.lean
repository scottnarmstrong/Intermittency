module

public import MatrixChaos.Frozen.Defs.CRV13Thm1
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsCRVData
public import MatrixChaos.Frozen.Defs.IsCRVField
public import MatrixChaos.Frozen.Defs.crvMass
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Comparisons.CRV.L2Trace
import MatrixChaos.Comparisons.CRV.Mass
import MatrixChaos.Comparisons.CRV.Moments

/-! # Proof of `not_identDistrib_crv_energyLimit_of_crv13`

Source: `sections/11-pf-comparisons.tex:59`, last sentence. Let `ℓ` be small, `μ` an `L²` limit of
`μ^ε(B_ℓ)`. By `tendsto_lintegral_trace_sq_of_tendstoInL2`, `E tr(μ²) = lim E tr(μ^ε(B_ℓ)²)`, which
is `m₂(B_ℓ)` by the first clause of `CRV13Thm1`; equality in law would make it `E tr(𝓜_∞(B_ℓ)²)`,
which differs from `m₂(B_ℓ)` for small `ℓ`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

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
        ¬ IdentDistrib μ (fun ω => symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ)) P' P := by
  obtain ⟨m₂, hconv, C, hC, hasymp⟩ := h d hd θ gstar L K Keps hcrv hg
  filter_upwards [Comparisons.eventually_lintegral_trace_energyLimit_sq_ne hd hS hΩ hk₀ hX hβ hν
    hC hcrv.gstar_pos (m := fun ℓ => m₂ (Metric.ball 0 ℓ)) hasymp] with ℓ hℓ
  intro Ω' _ P' _ Xε hXε μ hμ hid
  have hlim := Comparisons.tendsto_lintegral_trace_sq_of_tendstoInL2 (P := P')
    (a := fun ε => crvMass P' (Xε ε) (Metric.ball 0 ℓ)) (l := 𝓝[>] 0)
    (by
      filter_upwards [Ioo_mem_nhdsGT hcrv.L_pos] with ε hε
      exact Comparisons.crvMass_transpose P' (hXε ε hε).symm _) hμ
  have h1 := tendsto_nhds_unique hlim
    (hconv _ Metric.isBounded_ball measurableSet_ball Ω' P' Xε hXε)
  have hmeas : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => ENNReal.ofReal ((M ^ 2).trace) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact (continuous_id.pow 2).matrix_trace
  exact hℓ ((hid.comp hmeas).lintegral_eq.symm.trans h1)

end MatrixChaos.Provider
