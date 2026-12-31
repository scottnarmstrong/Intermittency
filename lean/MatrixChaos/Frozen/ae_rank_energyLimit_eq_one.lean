module

import MatrixChaos.Provider.ae_rank_energyLimit_eq_one
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2

/-! # `ae_rank_energyLimit_eq_one`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:402`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.5(vi): under (K2), `σ_S² > 0` and `β ≠ 0`, almost surely the density of `𝓜_∞` with
respect to its trace `tr 𝓜_∞` is a matrix of rank one at `tr 𝓜_∞`-almost every point. -/
theorem ae_rank_energyLimit_eq_one (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(ν ω), (dens ω x).rank = 1 :=
  by exact MatrixChaos.Provider.ae_rank_energyLimit_eq_one hd hS hΩ hk₀ hX hβ hν

end MatrixChaos
