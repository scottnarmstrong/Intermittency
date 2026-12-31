module

public import MatrixChaos.Frozen.Defs.partitionExponent

/-! # `lowerPartitionRate`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:467-472`.

A general definition, used in §4.4 and §12, in *Quenched intermittency* and in *The multifractal structure*. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*}

variable [MeasurableSpace X]

/-- The lower partition rate `T̲(q; μ, ·) := liminf_N T_N(q; μ, 𝒬_N)` for cells `𝒬_N` of scale `N`
(`01-statements.tex:472`). -/
noncomputable def lowerPartitionRate (μ : Measure X) (q : ℝ)
    (𝒬 : ℕ → Finset (Set X)) (hq : q ≠ 0) (start : ℕ) (hstart : 0 < start)
    (h𝒬 : ∀ N, start ≤ N → (𝒬 N).Nonempty)
    (hBorel : ∀ N, start ≤ N → ∀ Q ∈ 𝒬 N, MeasurableSet Q) : EReal :=
  liminf (fun N =>
    partitionExponent μ q (𝒬 (N + start)) (N + start) (by omega) hq
      (h𝒬 _ (by omega)) (hBorel _ (by omega))) atTop

end MatrixChaos
