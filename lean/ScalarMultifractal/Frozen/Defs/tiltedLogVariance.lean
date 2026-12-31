module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # `tiltedLogVariance`

Source: *The multifractal structure*, `sections/02-results.tex:224, sections/10-typical.tex:62`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `v_n(q)` (Theorem 3.17, `02-results.tex:224`; `10-typical.tex:62`): the variance of `log P(Q)` when `Q ∈ 𝒬` has
the law proportional to `P(Q)^q`, for weights `P(Q) ∈ [0, 1]` on `𝒬` of which one is positive; the cells with
`P(Q) = 0` carry no tilted mass and are omitted. The normalizer `Z` is positive on this domain, and the value is
`E[log² P] − E[log P]²` under the tilted law. -/
@[expose] def tiltedLogVariance (𝒬 : Finset (Set (Vec d)))
    (P : {w : Set (Vec d) → ℝ≥0∞ //
      (∀ Q ∈ 𝒬, w Q ≤ 1) ∧ ∃ Q ∈ 𝒬, 0 < w Q}) (q : ℝ) : ℝ := by
  classical
  exact
    let pos := 𝒬.filter fun Q ↦ 0 < P.1 Q
    let Z := ∑ Q ∈ pos, (P.1 Q).toReal ^ q
    (∑ Q ∈ pos, (P.1 Q).toReal ^ q * (Real.log (P.1 Q).toReal) ^ 2) / Z -
      ((∑ Q ∈ pos, (P.1 Q).toReal ^ q * Real.log (P.1 Q).toReal) / Z) ^ 2

end

end ScalarMultifractal
