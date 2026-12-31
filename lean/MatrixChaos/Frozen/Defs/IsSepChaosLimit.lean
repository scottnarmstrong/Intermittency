module

public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.testSmul
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `IsSepChaosLimit`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:371`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `M` is the random distribution of Theorem 4.4(i) (`01-statements.tex:371`): a random
distribution such that `E[‖χ M_t - χ M‖²_{H^{-s}}] → 0` as `t → ∞` for every `χ ∈ C_c^∞(ℝ^d)` and
every `s > α_β / 2`, where `M_t` has the density `E'_t` for any jointly measurable version `E'`. The
pairing of `χ M_t - χ M` with `Φ` is `⟨χ Φ, M_t⟩ - ⟨χ Φ, M⟩`. -/
def IsSepChaosLimit (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤) : Prop :=
  IsRandomDistribution M ∧
    ∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsJointVersion hX β E' →
      ∀ (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (s : ℝ),
        β ^ 2 * tensorC σS2 σΩ2 / 2 < s →
        Tendsto (fun t : ℝ≥0 => ∫⁻ ω, sobolevNegNorm s (fun Φ =>
            funPairing (testMatrix (testSmul χ Φ)) (E' t ω) - matPairing (testSmul χ Φ) (M ω))
              ^ 2 ∂P) atTop (𝓝 0)

end MatrixChaos
