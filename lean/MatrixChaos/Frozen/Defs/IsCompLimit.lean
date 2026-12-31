module

public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix

/-! # `IsCompLimit`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:265`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `M` is the limit `M^comp` of Proposition 3.4(ii) for the flow `φ`: a random distribution such
that `⟨Φ, M^comp_t⟩ → ⟨Φ, M⟩` in `L²(P)` as `t → ∞` for every matrix test function `Φ`, where
`⟨Φ, M^comp_t⟩ = ∫ Φ(x) : E_t(x) dx`. -/
def IsCompLimit (P : Measure Ω)
    (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤) : Prop :=
  IsRandomDistribution M ∧
    ∀ Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      MemLp (fun ω => matPairing Φ (M ω)) 2 P ∧
        Tendsto (fun t : ℝ≥0 => eLpNorm
          (fun ω => funPairing (testMatrix Φ) (compE φ 0 t ω) - matPairing Φ (M ω)) 2 P)
          atTop (𝓝 0)

end MatrixChaos
