module

import MatrixChaos.Provider.ae_mutuallySingular_energyLimit
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2

/-! # `ae_mutuallySingular_energyLimit`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:401`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.5(v), second sentence: under (K2), `σ_S² > 0`, `β ≠ 0` and `a_E < 2d`, almost
surely `𝓜_∞` is singular with respect to the Lebesgue measure (equivalently, so is its trace). -/
theorem ae_mutuallySingular_energyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (haE : energyExponent d σS2 β < 2 * d) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) :
    ∀ᵐ ω ∂P, ν ω ⟂ₘ volume :=
  by exact MatrixChaos.Provider.ae_mutuallySingular_energyLimit hd hS hΩ hk₀ hX hβ haE hν

end MatrixChaos
