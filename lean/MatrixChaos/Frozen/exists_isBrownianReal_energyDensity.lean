module

import MatrixChaos.Provider.exists_isBrownianReal_energyDensity
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.sepChaos
public import MatrixChaos.Frozen.Defs.tensorB
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.Probability.BrownianMotion.Basic

/-! # `exists_isBrownianReal_energyDensity`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:390`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.5(i), second sentence: for `x ∈ ℝ^d` and `e ∈ S^{d-1}` there is a standard Brownian
motion `B` with `e · 𝓟_t(x) e = exp(2 β b(𝖢)^{1/2} B_t - 2 b(𝖢) β² t)` for all `t ≥ 0`, almost
surely; for every continuous version `Y` of `(E_t(x))_t`. -/
theorem exists_isBrownianReal_energyDensity (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    (hβ : β ≠ 0) (x : EuclideanSpace ℝ (Fin d)) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : IsContinuousVersion P Y fun t => sepChaos hX β t x) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        e ⬝ᵥ ((Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω)) *ᵥ e) =
          Real.exp (2 * β * Real.sqrt (tensorB d σS2) * B t ω -
            2 * tensorB d σS2 * β ^ 2 * t) :=
  by exact MatrixChaos.Provider.exists_isBrownianReal_energyDensity hd hS hΩ hk₀ hk₀1 hX hβ x he hY

end MatrixChaos
