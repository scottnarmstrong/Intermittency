module

import MatrixChaos.Provider.ae_eq_of_isCompFlow
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow

/-! # `ae_eq_of_isCompFlow`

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

/-- Well-definedness of "the flow" (not a statement of the paper; `01-statements.tex:221` and
`01-statements.tex:226` "the flow", Proposition 3.3(i) "a version which is a flow"): two flows of
(e.comp.flow) for the same noise and intensity are indistinguishable. -/
theorem ae_eq_of_isCompFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g)
    {φ φ' : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : IsCompFlow P W g φ) (hφ' : IsCompFlow P W g φ') :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → φ s t ω = φ' s t ω :=
  by exact MatrixChaos.Provider.ae_eq_of_isCompFlow hd hQ hW hg hφ hφ'

end MatrixChaos
