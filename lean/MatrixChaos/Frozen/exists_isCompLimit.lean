module

import MatrixChaos.Provider.exists_isCompLimit
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit

/-! # `exists_isCompLimit`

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

/-- Proposition 3.4(ii), first sentence: there is a random distribution `M^comp` such that
`⟨Φ, M^comp_t⟩ → ⟨Φ, M^comp⟩` in `L²(P)` as `t → ∞`, for every `Φ ∈ C_c^∞(ℝ^d; ℝ^{d×d})`. -/
theorem exists_isCompLimit (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) :
    ∃ M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P φ M :=
  by exact MatrixChaos.Provider.exists_isCompLimit hd hQ hW hγ hφ

end MatrixChaos
