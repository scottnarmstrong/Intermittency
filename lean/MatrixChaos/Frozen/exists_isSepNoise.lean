module

import MatrixChaos.Provider.exists_isSepNoise
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2

/-! # `exists_isSepNoise`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:330-343`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of Definition 4.2 (not a statement of the paper): for `σ_S², σ_Ω² ≥ 0` and every
kernel which satisfies (K2) with `κ₀ = 1` (hence (K1) with `κ₀ = 1`), a noise as in Definition 4.2
exists. -/
theorem exists_isSepNoise (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsSepNoise P X σS2 σΩ2 k₀ :=
  by exact MatrixChaos.Provider.exists_isSepNoise hd hS hΩ hk₀

end MatrixChaos
