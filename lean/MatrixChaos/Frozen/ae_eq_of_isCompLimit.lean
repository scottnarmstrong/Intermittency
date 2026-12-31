module

import MatrixChaos.Provider.ae_eq_of_isCompLimit
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit

/-! # `ae_eq_of_isCompLimit`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:265`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Well-definedness of "the limit `M^comp`" (not a statement of the paper; as
`ae_eq_of_isSepChaosLimit`): two random distributions with the property of Proposition 3.4(ii) agree
almost surely. -/
theorem ae_eq_of_isCompLimit (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M M' : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M) (hM' : IsCompLimit P φ M') :
    ∀ᵐ ω ∂P, M ω = M' ω :=
  by exact MatrixChaos.Provider.ae_eq_of_isCompLimit hd hQ hW hγ hφ hM hM'

end MatrixChaos
