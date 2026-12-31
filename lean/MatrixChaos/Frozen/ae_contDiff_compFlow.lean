module

import MatrixChaos.Provider.ae_contDiff_compFlow
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow

/-! # `ae_contDiff_compFlow`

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

/-- Proposition 3.3(i), second assertion, second part: the flow is of class `C^∞`: almost surely
`φ_{s,t}` and `φ_{s,t}⁻¹` are `C^∞` for all `s ≤ t` (with `exists_isCompFlow`: the solution has a
version which is a flow of `C^∞` diffeomorphisms). -/
theorem ae_contDiff_compFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) (hφ : IsCompFlow P W g φ) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      ContDiff ℝ (⊤ : ℕ∞) (φ s t ω) ∧ ContDiff ℝ (⊤ : ℕ∞) (compInvFlow φ s t ω) :=
  by exact MatrixChaos.Provider.ae_contDiff_compFlow hd hQ hW hg hφ

end MatrixChaos
