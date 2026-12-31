module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `compEulerFlow`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:213-227`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The Euler composition `Ψ_{N-1} ∘ ⋯ ∘ Ψ_1 ∘ Ψ_0` for (e.comp.flow) on the `N` equal
subintervals `[t_j, t_{j+1}]` of `[s, t]`, `t_j = s + j (t - s)/N`, with the Euler maps
`Ψ_j(y) = y - g(t_j)^{1/2} (W_{t_{j+1}}(y) - W_{t_j}(y))` (for `g ≡ γ`: `β = γ^{1/2}`). -/
noncomputable def compEulerFlow
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  (List.range N).foldl
    (fun f j => (fun y => y - Real.sqrt (g (s + j * (t - s) / N)) •
      (W (s + (j + 1) * (t - s) / N) ω y - W (s + j * (t - s) / N) ω y)) ∘ f) id

end MatrixChaos
