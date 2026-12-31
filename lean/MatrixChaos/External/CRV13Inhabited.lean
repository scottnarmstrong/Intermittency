module

public import MatrixChaos.Frozen.Defs.IsCRVData
public import MatrixChaos.Frozen.Defs.IsCRVField
import MatrixChaos.Frozen.exists_isCRVField

/-! # Non-vacuity of the external input `CRV13Thm1`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:497-506`.

Non-vacuity of `MatrixChaos.External.CRV13Thm1` (not a statement of the paper): every premise of its
convergence clause is met, at `A = B(0, ℓ)` and on a probability space in `Type`. The proof is
`MatrixChaos.exists_isCRVField`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.External

variable {d : ℕ}

/-- The hypotheses of `CRV13Thm1` (at universe `0`) are satisfiable for every `d ≥ 2` and
`g_* ∈ (0, d)`: there are data `(θ, L, K, K_ε)` with `IsCRVData` (here `θ = 1/(d - 1)`) and, on one
probability space, fields `X^ε`, `0 < ε < L`, with `IsCRVField`; every ball `B(0, ℓ)` is a bounded
Borel set. -/
theorem crv13Thm1_nonvacuous (hd : 2 ≤ d) {gstar : ℝ} (hg : 0 < gstar) (hg' : gstar < d) :
    ∃ (θ L : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsCRVData θ gstar L K Keps ∧
      (∀ ℓ : ℝ, Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ℓ) ∧
        MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ℓ)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (Xε : ℝ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsProbabilityMeasure P ∧ ∀ ε ∈ Set.Ioo 0 L, IsCRVField P (Xε ε) θ (Keps ε) := by
  obtain ⟨L, K, Keps, hdata, hfields⟩ := MatrixChaos.exists_isCRVField hd hg hg'
  exact ⟨_, L, K, Keps, hdata, fun ℓ => ⟨Metric.isBounded_ball, measurableSet_ball⟩, hfields⟩

end MatrixChaos.External
