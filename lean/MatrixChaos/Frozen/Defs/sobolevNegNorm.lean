module

public import MatrixChaos.Frozen.Defs.sobolevNormSq

/-! # `sobolevNegNorm`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:12`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The `H^{-s}` norm (`01-statements.tex:12`) of the matrix-valued distribution `u` whose pairing
with the matrix test functions is `L Φ = ⟨Φ, u⟩`, in dual form:
`‖u‖_{H^{-s}} = sup {|⟨Φ, u⟩| : Φ ∈ C_c^∞(ℝ^d; ℝ^{d×d}), ‖Φ‖_{H^s} ≤ 1}`, which is `⊤` if
`u ∉ H^{-s}`. -/
noncomputable def sobolevNegNorm (s : ℝ)
    (L : (Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ) : ℝ≥0∞ :=
  ⨆ (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (_ : sobolevNormSq s Φ ≤ 1), ‖L Φ‖ₑ

end MatrixChaos
