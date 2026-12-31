module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # `C^k` regularity from a tower of coordinate derivatives

The `r`-th derivative of a map of `ℝ^d` is described by its values `Ψ r a` on the basis tuples
`a : Fin r → Fin d`. If each `Ψ r a` has the derivative `Ξ r a` whose value on the `j`-th basis vector
is `Ψ (r + 1) (j, a)`, and the last level `Ψ k a` is continuous, then `Ψ 0` is of class `C^k`
(downward induction, `sections/07-pf-composition.tex:3`, Kun86 Cor 2.4.5).
-/

public section

namespace MatrixChaos

variable {d : ℕ}

/-- **Tower of coordinate derivatives.** -/
theorem contDiff_of_coordinate_tower {k : ℕ}
    (Ψ : (r : ℕ) → (Fin r → Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ξ : (r : ℕ) → (Fin r → Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hΨ : ∀ r < k, ∀ a x, HasFDerivAt (Ψ r a) (Ξ r a x) x)
    (hΞ : ∀ r < k, ∀ a j x, Ξ r a x (EuclideanSpace.single j 1) = Ψ (r + 1) (Fin.cons j a) x)
    (hc : ∀ a, Continuous (Ψ k a)) (a : Fin 0 → Fin d) : ContDiff ℝ k (Ψ 0 a) := by
  have key : ∀ m r : ℕ, r + m = k → ∀ a, ContDiff ℝ m (Ψ r a) := by
    intro m
    induction m with
    | zero =>
      intro r hr a
      obtain rfl : r = k := by omega
      exact contDiff_zero.2 (hc a)
    | succ m ih =>
      intro r hr a
      have hrk : r < k := by omega
      refine contDiff_succ_iff_hasFDerivAt.2 ⟨Ξ r a, contDiff_clm_apply_iff.2 fun v => ?_,
        hΨ r hrk a⟩
      have hv : ∀ x, Ξ r a x v = ∑ j, v j • Ψ (r + 1) (Fin.cons j a) x := fun x => by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
        simp [map_sum, hΞ r hrk a, EuclideanSpace.basisFun_apply]
      simp_rw [hv]
      exact ContDiff.sum fun j _ => (ih (r + 1) (by omega) _).const_smul _
  exact key k 0 (by omega) a

end MatrixChaos
