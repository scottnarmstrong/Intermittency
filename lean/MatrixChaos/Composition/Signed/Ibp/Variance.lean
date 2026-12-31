module

public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance

/-! # A positive variance is not the law of an almost surely null variable

The comparison theorems of Theorem 5.1 (`sections/11-pf-comparisons.tex:11-22`) separate two laws by
a variance: a pairing of the composition chaos vanishes almost surely, while the other has positive
variance.
-/

public section

open MeasureTheory ProbabilityTheory

namespace MatrixChaos

/-- A real random variable of positive variance is not identically distributed with an almost surely
null one. -/
theorem not_identDistrib_of_variance_pos_of_ae_eq_zero {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : 0 < variance X μ) (hY : ∀ᵐ ω ∂ν, Y ω = 0) : ¬ IdentDistrib X Y μ ν := fun h => by
  have h0 : variance Y ν = 0 := by
    rw [variance_congr (Y := (0 : Ω' → ℝ)) hY, variance_zero]
  exact hX.ne' (h.variance_eq.trans h0)

end MatrixChaos
