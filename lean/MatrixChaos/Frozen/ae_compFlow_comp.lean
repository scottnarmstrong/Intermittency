module

import MatrixChaos.Provider.ae_compFlow_comp
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow

/-! # `ae_compFlow_comp`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:235-240`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(i), flow property: almost surely `φ_{r,t} = φ_{s,t} ∘ φ_{r,s}` for all
`r ≤ s ≤ t`. -/
theorem ae_compFlow_comp (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) (hφ : IsCompFlow P W g φ) :
    ∀ᵐ ω ∂P, ∀ r s t : ℝ≥0, r ≤ s → s ≤ t → φ r t ω = φ s t ω ∘ φ r s ω :=
  by exact MatrixChaos.Provider.ae_compFlow_comp hd hQ hW hg hφ

end MatrixChaos
