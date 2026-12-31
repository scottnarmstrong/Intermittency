module

import MatrixChaos.Provider.energy_pair_bounds
public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.sepChaos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `energy_pair_bounds`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:394-398`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 4.5(ii), (e.energy.pair): under (K2) (with `κ₀ = 1`), `σ_S² > 0` and `β ≠ 0`, there
is `c₋ > 0`, depending only on `(d, 𝖢, β, k₀)`, such that for every integer `n ≥ 0`, every
`e ∈ S^{d-1}` and all `x, y` with `0 < |x - y| < 1`, with `j := n ∧ ⌈log(1/|x - y|)⌉`,
`c₋ e^{a_E j} ≤ E[(e · 𝓟_n(x) e)(e · 𝓟_n(y) e)] ≤ e^{a_E j}`. -/
theorem energy_pair_bounds (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) {β : ℝ}
    (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (n : ℕ) (e : Fin d → ℝ), e ⬝ᵥ e = 1 →
      ∀ x y : EuclideanSpace ℝ (Fin d), 0 < ‖x - y‖ → ‖x - y‖ < 1 →
        Integrable (fun ω =>
          (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω x *ᵥ e)) *
            (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω y *ᵥ e))) P ∧
        c * Real.exp (energyExponent d σS2 β * (min n ⌈Real.log (1 / ‖x - y‖)⌉₊ : ℕ)) ≤
          ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω x *ᵥ e)) *
            (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω y *ᵥ e)) ∂P ∧
        ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω x *ᵥ e)) *
            (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω y *ᵥ e)) ∂P ≤
          Real.exp (energyExponent d σS2 β * (min n ⌈Real.log (1 / ‖x - y‖)⌉₊ : ℕ)) :=
  by exact MatrixChaos.Provider.energy_pair_bounds hd hS hΩ hβ k₀

end MatrixChaos
