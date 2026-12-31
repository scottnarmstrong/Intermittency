module

public import Mathlib.Probability.Moments.Variance

/-! # `crvCov`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:495-500`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The covariance pattern of the fields of [CRV13] (`01-statements.tex:497`): for `i ≤ j` and `k ≤ l`,
`E[X_ij(x) X_kl(y)] = crvCov θ i j k l · K_ε(x - y)`, with `(1 + θ) δ_ik - θ` between diagonal entries,
`(1 + θ)/2` for an entry above the diagonal with itself, and `0` otherwise (the entries above the diagonal are
independent of each other and of the diagonal). -/
noncomputable def crvCov (θ : ℝ) (i j k l : Fin d) : ℝ :=
  if i = j ∧ k = l then (if i = k then 1 else -θ)
  else if i = k ∧ j = l then (1 + θ) / 2 else 0

end MatrixChaos
