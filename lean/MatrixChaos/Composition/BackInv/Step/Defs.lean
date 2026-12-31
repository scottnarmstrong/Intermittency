module

public import MatrixChaos.Composition.BackInv.Step.Moment
public import MatrixChaos.Composition.BackInv.Telescope

/-! # The one-step error `e_j(z) = Ψ_j(Ψ̃_j(z)) - z` of the Euler schemes

`backInvStep W g s t N j ω z` is the forward Euler step after the backward Euler step on
`[t_j, t_{j+1}]`, `t_j = s + j (t - s)/N`. With `ξ = W_{t_{j+1}} - W_{t_j}` and `β = g(t_j)^{1/2}`
it equals `stepErr β ξ z = β (ξ z - ξ (z + β ξ z))`.
-/

public section

open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

/-- The one-step error of the forward Euler step after the backward Euler step on the `j`-th
subinterval. -/
@[expose] noncomputable def backInvStep
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (N j : ℕ) (ω : Ω) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  eulerFwdStep W g s t N j ω (eulerBwdStep W g s t N j ω z) - z

theorem backInvStep_eq_stepErr
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (N j : ℕ) (ω : Ω) (z : EuclideanSpace ℝ (Fin d)) :
    backInvStep W g s t N j ω z =
      stepErr (Real.sqrt (g (s + j * (t - s) / N)))
        (fun y => W (s + (j + 1) * (t - s) / N) ω y - W (s + j * (t - s) / N) ω y) z := by
  simp only [backInvStep, eulerFwdStep, eulerBwdStep, stepErr, smul_sub]
  abel

end MatrixChaos
