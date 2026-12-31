module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `compEulerBack`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:213-227`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The backward Euler composition `Ψ̃_0 ∘ Ψ̃_1 ∘ ⋯ ∘ Ψ̃_{N-1}` for the first equation of
(e.comp.back), with `Ψ̃_j(y) = y + g(t_j)^{1/2} (W_{t_{j+1}}(y) - W_{t_j}(y))`: the latest
increment acts first, at the position reached from the later times. -/
noncomputable def compEulerBack
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  (List.range N).foldr
    (fun j f => (fun y => y + Real.sqrt (g (s + j * (t - s) / N)) •
      (W (s + (j + 1) * (t - s) / N) ω y - W (s + j * (t - s) / N) ω y)) ∘ f) id

end MatrixChaos
