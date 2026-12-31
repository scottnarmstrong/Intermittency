module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Composition.Unique.Basic

/-! Proof of `MatrixChaos.ae_eq_of_isCompFlow`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Two flows of (e.comp.flow) for the same noise and intensity are indistinguishable. -/
theorem ae_eq_of_isCompFlow (_hd : 2 ≤ d) (_hQ : IsIsotropicDivFreeCov Q)
    (_hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (_hg : Continuous g)
    {φ φ' : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : IsCompFlow P W g φ) (hφ' : IsCompFlow P W g φ') :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → φ s t ω = φ' s t ω := by
  have _ : IsProbabilityMeasure P := inferInstance -- binder of the statement
  exact hφ.ae_eq hφ'

end MatrixChaos.Provider
