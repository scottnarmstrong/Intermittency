module

public import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.Moments.Steps

/-! # The discrete equation of the Euler Jacobian, exactly

Along times `τ`, the derivative of the Euler composition in a direction `v` satisfies
`D F_{N}(x) v - v = ∑_{k<N} b_k D(V_{τ(k+1)} - V_{τ k})(F_k(x)) (D F_k(x) v)`
(`sections/07-pf-composition.tex:3`; the chain rule `fderiv_flowEuler_map_range_succ`).
-/

public section

open Finset
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {b : ℝ≥0 → ℝ≥0 → ℝ}

/-- **The Euler Jacobian equation.** -/
theorem fderiv_flowEuler_map_range_sub_eq_sum (hV : ∀ u ω, Differentiable ℝ (V u ω)) (τ : ℕ → ℝ≥0)
    (ω : Ω) (x v : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v - v =
      ∑ k ∈ range N, b (τ k) (τ (k + 1)) •
        fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
          (flowEuler V b ((List.range (k + 1)).map τ) ω x)
          (fderiv ℝ (flowEuler V b ((List.range (k + 1)).map τ) ω) x v) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [sum_range_succ, ← ih, fderiv_flowEuler_map_range_succ hV τ N ω x]
    simp only [mul_apply_eq_comp, add_apply, one_apply_eq_self, smul_apply]
    abel

end MatrixChaos
