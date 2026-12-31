module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! # `DoubleLimitHyp`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:297-301`. -/

@[expose] public section

open Filter Topology

namespace MatrixChaos

/-- The hypothesis (e.double.hyp) (`01-statements.tex:297–301`) on points `x_i` and numbers `u_i` depending on
`γ ∈ (0, 1]`: as `γ → 0`, `γ u_i → λ_i ∈ [0, ∞)` and
`γ log₊ (1 / (|x_i - x_j| ∨ e^{-u_i} ∨ e^{-u_j})) → λ_ij ∈ [0, ∞)`. -/
def DoubleLimitHyp {d m : ℕ} (x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)) (u : ℝ → Fin m → ℝ)
    (lam : Fin m → ℝ) (lam₂ : Fin m → Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i ∧ Tendsto (fun γ => γ * u γ i) (𝓝[>] 0) (𝓝 (lam i))) ∧
  ∀ i j, 0 ≤ lam₂ i j ∧
    Tendsto (fun γ => γ * Real.posLog
      (1 / max (max ‖x γ i - x γ j‖ (Real.exp (-u γ i))) (Real.exp (-u γ j))))
      (𝓝[>] 0) (𝓝 (lam₂ i j))

end MatrixChaos
