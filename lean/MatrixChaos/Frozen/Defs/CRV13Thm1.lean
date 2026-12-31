module

public import MatrixChaos.Frozen.Defs.IsCRVData
public import MatrixChaos.Frozen.Defs.IsCRVField
public import MatrixChaos.Frozen.Defs.crvMass
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The external input `CRV13Thm1` of *Matrix multiplicative chaos* ([CRV13, Theorem 1], second-moment part; Theorem 5.3)

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:497-508` (the setting at 497, Theorem 5.3 =
`t.crv` at 499-506 with (5.4) = `e.crv.ball`, the remark at 508); Theorem 5.3 cites [CRV13, Theorem 1 and
Section 3.3].

This is the statement of a published theorem. It is proved in this library:
`MatrixChaos.Comparisons.crv13Thm1` (`Comparisons/CRVLimit/Main.lean`). Results with the suffix `_of_crv13`
take it as a hypothesis; the same results without the suffix do not. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Asymptotics
open scoped NNReal ENNReal

namespace MatrixChaos.External

universe u

/-- [CRV13, Theorem 1 and §3.3] (Chevillard, Rhodes and Vargas), second-moment part, with CRV13's matrix size
`N` equal to the dimension `d`; this is Theorem 5.3 of *Matrix multiplicative chaos*, with the remark after it
(`01-statements.tex:508`, "each `E[tr(μ^ε(A)²)]` depends only on the covariance of `X^ε`"): for `d ≥ 2` and
data `(θ, g_*, L, K, K_ε)` as in `IsCRVData` with `g_* < d`, there is `m₂ = m₂^CRV : Set ℝ^d → ℝ≥0`, chosen
before the probability space and the fields, such that
* for every bounded Borel `A` and all fields `X^ε`, `0 < ε < L`, as in `IsCRVField` on any
  probability space, `E[tr(μ^ε(A)²)] → m₂(A)` as `ε → 0⁺` (second moments in `[0, ∞]`; the limit
  is finite);
* there is `C ∈ (0, ∞)` with `m₂(B(0, ℓ)) ~ C ℓ^{2d - g_*} (g_* log(1/ℓ))^{-(d - 1)/2}` as `ℓ → 0⁺`.

The `L²(P)` convergence of `μ^ε(A)` asserted in [CRV13, Theorem 1] is not included (`01-statements.tex:508`). -/
def CRV13Thm1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (θ gstar L : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
      (Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsCRVData θ gstar L K Keps → gstar < d →
      ∃ m₂ : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0,
        (∀ A : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded A → MeasurableSet A →
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (Xε : ℝ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
            (∀ ε ∈ Set.Ioo 0 L, IsCRVField P (Xε ε) θ (Keps ε)) →
            Tendsto (fun ε => ∫⁻ ω, ENNReal.ofReal ((crvMass P (Xε ε) A ω ^ 2).trace) ∂P)
              (𝓝[>] 0) (𝓝 (m₂ A))) ∧
        ∃ C : ℝ, 0 < C ∧
          (fun ℓ : ℝ => (m₂ (Metric.ball 0 ℓ) : ℝ)) ~[𝓝[>] 0]
            fun ℓ => C * ℓ ^ (2 * (d : ℝ) - gstar) *
              (gstar * Real.log (1 / ℓ)) ^ (-((d : ℝ) - 1) / 2)

end MatrixChaos.External
