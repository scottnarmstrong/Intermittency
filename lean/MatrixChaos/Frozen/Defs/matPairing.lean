module

public import Mathlib.Analysis.Distribution.Distribution

/-! # `matPairing`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:12`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- The pairing `⟨Φ, M⟩ := ∑_ij (M Φ_ij)_ij` of a matrix test function with a matrix-valued
distribution (`01-statements.tex:12`). -/
noncomputable def matPairing
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (M : Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤) : ℝ :=
  ∑ i, ∑ j, M (Φ i j) i j

end MatrixChaos
