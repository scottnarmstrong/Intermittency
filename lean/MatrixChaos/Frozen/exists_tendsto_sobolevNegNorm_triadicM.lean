module

import MatrixChaos.Provider.exists_tendsto_sobolevNegNorm_triadicM
public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.testSmul
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.alphaDisc
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.triadicE
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `exists_tendsto_sobolevNegNorm_triadicM`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:455`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 4.10(i), the `H^{-s}` assertion of Theorem 4.4(i) for `M_N^disc`: if `m_β ≠ 0`
and `α_β^disc < d`, there is a random distribution `M^disc` such that
`E[‖χ M_N^disc - χ M^disc‖²_{H^{-s}}] → 0` as `N → ∞` for every `χ ∈ C_c^∞(ℝ^d)` and every
`s > α_β^disc / 2` (with the fields jointly measurable in `(ω, x)`). -/
theorem exists_tendsto_sobolevNegNorm_triadicM (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) (β : ℝ) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK1 k₀) [IsProbabilityMeasure P] (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hXm : ∀ k, Measurable (Function.uncurry (X k))) (hm : mBeta P X β ≠ 0)
    (hα : alphaDisc P X β < d) :
    ∃ M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (Matrix (Fin d) (Fin d) ℝ) ⊤,
      IsRandomDistribution M ∧
      ∀ (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (s : ℝ),
        alphaDisc P X β / 2 < s →
        Tendsto (fun N : ℕ => ∫⁻ ω, sobolevNegNorm s (fun Φ =>
            funPairing (testMatrix (testSmul χ Φ)) (triadicE P X β N ω) -
              matPairing (testSmul χ Φ) (M ω)) ^ 2 ∂P) atTop (𝓝 0) :=
  by exact MatrixChaos.Provider.exists_tendsto_sobolevNegNorm_triadicM hd hS hΩ hne β hk₀ hX hXm hm hα

end MatrixChaos
