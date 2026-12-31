module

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
import MatrixChaos.Common.RandDist.Existence
import MatrixChaos.Triadic.Dist.Cauchy
import MatrixChaos.Triadic.Limit.Decay

/-! Proof of `MatrixChaos.exists_tendsto_sobolevNegNorm_triadicM`: Proposition 4.10(i), `H^{-s}` assertion: for
`m_β ≠ 0` and `α_β^disc < d` the random distribution `M^disc` with `E[‖χ M_N^disc - χ M^disc‖²_{H^{-s}}] → 0` exists. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 4.10(i), the `H^{-s}` assertion of Theorem 4.4(i) for `M_N^disc`: if `m_β ≠ 0`
and `α_β^disc < d`, there is a random distribution `M^disc` such that
`E[‖χ M_N^disc - χ M^disc‖²_{H^{-s}}] → 0` as `N → ∞` for every `χ ∈ C_c^∞(ℝ^d)` and every
`s > α_β^disc / 2` (with the fields jointly measurable in `(ω, x)`). -/
theorem exists_tendsto_sobolevNegNorm_triadicM (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (_hS : 0 ≤ σS2)
    (_hΩ : 0 ≤ σΩ2) (_hne : (σS2, σΩ2) ≠ (0, 0)) (β : ℝ) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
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
              matPairing (testSmul χ Φ) (M ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  have h0 : 0 ≤ alphaDisc P X β :=
    (Triadic.abs_triadic_correlation_prod_le hd hX ((hXm 0).of_uncurry_right (y := 0)) hk₀ hm).1
  exact exists_randomDistribution_of_cauchy (s₀ := alphaDisc P X β / 2) (by positivity)
    (fun N => Triadic.measurable_triadicE hXm N)
    (fun N χ => Triadic.ae_memLp_test_mul_triadicE hX hXm hm N χ)
    (fun χ _ hs => Triadic.tendsto_lintegral_sobolevNegNorm_triadicE_sub hd hX hXm hk₀ hm hα χ hs)

end MatrixChaos.Provider
