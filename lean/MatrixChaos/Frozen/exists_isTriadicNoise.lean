module

import MatrixChaos.Provider.exists_isTriadicNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsTriadicNoise

/-! # `exists_isTriadicNoise`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:441-449`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of Definition 4.9 (not a statement of the paper): for `σ_S², σ_Ω² ≥ 0` and every
kernel which satisfies (K2) (hence (K1), by `SatisfiesK2.satisfiesK1`), fields as in Definition 4.9
exist, jointly measurable in `(ω, x)`. -/
theorem exists_isTriadicNoise (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    {κ₀ : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ κ₀ φ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsTriadicNoise P X σS2 σΩ2 k₀ ∧
      ∀ k, Measurable (Function.uncurry (X k)) :=
  by exact MatrixChaos.Provider.exists_isTriadicNoise hd hS hΩ hk₀

end MatrixChaos
