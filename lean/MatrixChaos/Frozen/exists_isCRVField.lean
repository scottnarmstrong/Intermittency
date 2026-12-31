module

import MatrixChaos.Provider.exists_isCRVField
public import MatrixChaos.Frozen.Defs.IsCRVData
public import MatrixChaos.Frozen.Defs.IsCRVField

/-! # `exists_isCRVField`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:495-500`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of the [CRV13] setting (not a statement of the paper): for `0 < g_* < d` there are
data as in `IsCRVData` (with `θ = 1/(d - 1)`) and, on one probability space, fields `X^ε`,
`0 < ε < L`, as in `IsCRVField`. -/
theorem exists_isCRVField (hd : 2 ≤ d) {gstar : ℝ} (hg : 0 < gstar) (hg' : gstar < d) :
    ∃ (L : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsCRVData (1 / ((d : ℝ) - 1)) gstar L K Keps ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsProbabilityMeasure P ∧
          ∀ ε ∈ Set.Ioo 0 L, IsCRVField P (X ε) (1 / ((d : ℝ) - 1)) (Keps ε) :=
  by exact MatrixChaos.Provider.exists_isCRVField hd hg hg'

end MatrixChaos
