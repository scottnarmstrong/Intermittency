module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # `CrossDoubleLimitHyp`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:309`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- The hypothesis of Theorem 3.6(iv) (`01-statements.tex:309–310`): (e.double.hyp) with `τ(u_i)` in
place of `γ u_i` and `τ(ℓ_ij)` in place of `γ ℓ_ij`, where `τ(u) = ∫_0^u γ(r) dr`,
`γ(r) = γ / (1 + ρ e^{2γr})` and `ℓ_ij = log₊ (1 / (|x_i - x_j| ∨ e^{-u_i} ∨ e^{-u_j}))`; as
`γ → 0`, `τ(u_i) → λ_i ∈ [0, ∞)` and `τ(ℓ_ij) → λ_ij ∈ [0, ∞)`. -/
def CrossDoubleLimitHyp {m : ℕ} (x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)) (u : ℝ → Fin m → ℝ)
    (ρ : ℝ → ℝ) (lam : Fin m → ℝ) (lam₂ : Fin m → Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i ∧ Tendsto (fun γ => ∫ r in (0 : ℝ)..u γ i, γ / (1 + ρ γ * Real.exp (2 * γ * r)))
    (𝓝[>] 0) (𝓝 (lam i))) ∧
  ∀ i j, 0 ≤ lam₂ i j ∧
    Tendsto (fun γ => ∫ r in (0 : ℝ)..Real.posLog
        (1 / max (max ‖x γ i - x γ j‖ (Real.exp (-u γ i))) (Real.exp (-u γ j))),
        γ / (1 + ρ γ * Real.exp (2 * γ * r)))
      (𝓝[>] 0) (𝓝 (lam₂ i j))

end MatrixChaos
