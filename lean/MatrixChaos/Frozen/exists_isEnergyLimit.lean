module

import MatrixChaos.Provider.exists_isEnergyLimit
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2

/-! # `exists_isEnergyLimit`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:399`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.5(iii): under (K2) (with `κ₀ = 1`), `σ_S² > 0` and `β ≠ 0`, almost surely `𝓜_t`
converges vaguely as `t → ∞` to a Radon measure `𝓜_∞` with values in `Sym₊(d)`. -/
theorem exists_isEnergyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0) :
    ∃ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
      (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsEnergyLimit hX β ν dens :=
  by exact MatrixChaos.Provider.exists_isEnergyLimit hd hS hΩ hk₀ hX hβ

end MatrixChaos
