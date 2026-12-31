module

public import MatrixChaos.Frozen.Defs.matPairing

/-! # `IsRandomDistribution`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:12`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- A random distribution (`01-statements.tex:12`): a map `M` from the probability space to
`𝒟'(ℝ^d; ℝ^{d×d})` such that every `⟨Φ, M⟩` is a random variable. -/
def IsRandomDistribution {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤) : Prop :=
  ∀ Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
    Measurable fun ω => matPairing Φ (M ω)

end MatrixChaos
