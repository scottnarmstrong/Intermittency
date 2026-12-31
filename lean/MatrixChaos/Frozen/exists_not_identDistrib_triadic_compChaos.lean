module

import MatrixChaos.Provider.exists_not_identDistrib_triadic_compChaos
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.alphaDisc
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.triadicE

/-! # `exists_not_identDistrib_triadic_compChaos`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:477-482`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 5.1(ii), last sentence: there is `β₁ = β₁(d, κ₀) > 0` (with `β₁ ≤ β₀(d, κ₀)`,
rendered by `m_β > 0 ∧ α_β^disc < d` as in `variance_triadic_lower_bound`) such that, for `𝖢 = Ĉ`, every
kernel satisfying (K2) with constant `κ₀` and `0 < |β| < β₁`, the laws of `M^disc` and `M^comp` (intensity
`γ = β²`) are different. -/
theorem exists_not_identDistrib_triadic_compChaos (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧
      ∀ (k₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2 k₀ κ₀ φ₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsTriadicNoise P X (1 / 2) (1 / 2) k₀ → (∀ k, Measurable (Function.uncurry (X k))) →
      ∀ β : ℝ, 0 < |β| → |β| < β₁ →
        (0 < mBeta P X β ∧ alphaDisc P X β < d) ∧
        ∀ Md : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
          (Matrix (Fin d) (Fin d) ℝ) ⊤, IsRandomDistribution Md →
          (∀ Φ : Fin d → Fin d →
              TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
            MemLp (fun ω => matPairing Φ (Md ω)) 2 P ∧
              Tendsto (fun N : ℕ => eLpNorm (fun ω =>
                funPairing (testMatrix Φ) (triadicE P X β N ω) - matPairing Φ (Md ω)) 2 P)
                atTop (𝓝 0)) →
        ∀ Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ, IsIsotropicDivFreeCov Q →
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsCompNoise P' W Q →
        ∀ φ : ℝ≥0 → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          IsCompFlow P' W (fun _ => β ^ 2) φ →
        ∀ Mc : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
          (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P' φ Mc →
        ∃ Φ : Fin d → Fin d →
            TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
          ¬ IdentDistrib (fun ω => matPairing Φ (Md ω)) (fun ω' => matPairing Φ (Mc ω')) P P' :=
  by exact MatrixChaos.Provider.exists_not_identDistrib_triadic_compChaos hd κ₀

end MatrixChaos
