module

public import Homogenization.Besov.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AnomalousScaling.Ext.Statements.TreeMoment
import Homogenization.Besov.Poincare.Projection

/-!
# The moment bound of the regular tree for triadic cubes

The descendants of a triadic cube form a regular tree with `3^d` children at each node. This module
restates `RegularTree.expect_rpow_le` for the means over the descendants of a cube.
-/

public section

open Homogenization
open scoped BigOperators

namespace AnomalousScaling

variable {d : ℕ}

private def childCube (Q : TriadicCube d) (a : Fin d → Fin 3) : TriadicCube d :=
  { scale := Q.scale - 1
    index := fun i ↦ 3 * Q.index i + (a i : ℤ) - 1 }

private theorem childCube_injective (Q : TriadicCube d) : Function.Injective (childCube Q) := by
  intro a b h
  funext i
  have h' := congrFun (congrArg TriadicCube.index h) i
  simp only [childCube] at h'
  exact Fin.ext (by omega)

private theorem descendantsAtDepth_one (Q : TriadicCube d) :
    descendantsAtDepth Q 1 = Finset.univ.image (childCube Q) := by
  simp only [descendantsAtDepth, Finset.singleton_biUnion]
  rfl

private theorem descendantsAverage_one (Q : TriadicCube d) (F : TriadicCube d → ℝ) :
    descendantsAverage Q 1 F = 𝔼 a, F (childCube Q a) := by
  rw [descendantsAverage, descendantsAtDepth_one,
    Finset.card_image_of_injective _ (childCube_injective Q),
    Finset.sum_image fun a _ b _ h ↦ childCube_injective Q h, Fintype.expect_eq_sum_div_card,
    Finset.card_univ, div_eq_inv_mul]

/-- The descendant at depth `n` reached by a sequence of children. -/
private def leafCube : (n : ℕ) → TriadicCube d → (Fin n → Fin d → Fin 3) → TriadicCube d
  | 0, Q, _ => Q
  | n + 1, Q, x => leafCube n (childCube Q (x 0)) (Fin.tail x)

private theorem below_leafCube {n : ℕ} (Q : TriadicCube d) (F : TriadicCube d → ℝ)
    (a : Fin d → Fin 3) : RegularTree.below (fun x ↦ F (leafCube (n + 1) Q x)) a =
      fun y ↦ F (leafCube n (childCube Q a) y) := by
  funext y
  rw [RegularTree.below, leafCube, Fin.cons_zero, Fin.tail_cons]

private theorem descendantsAverage_eq_expect : ∀ (n : ℕ) (Q : TriadicCube d)
    (F : TriadicCube d → ℝ), descendantsAverage Q n F = 𝔼 x, F (leafCube n Q x)
  | 0, Q, F => by
    have h : ∀ x : Fin 0 → Fin d → Fin 3, F (leafCube 0 Q x) = F Q := fun _ ↦ rfl
    simp only [h, Fintype.expect_const]
    simp [descendantsAverage, descendantsAtDepth]
  | n + 1, Q, F => by
    have h := descendantsAverage_add_eq_descendantsAverage_descendantsAverage Q 1 n F
    rw [add_comm 1 n] at h
    rw [RegularTree.expect_succ, h, descendantsAverage_one]
    refine Finset.expect_congr rfl fun a _ ↦ ?_
    rw [descendantsAverage_eq_expect n, below_leafCube]

private theorem childCube_mem (Q : TriadicCube d) (a : Fin d → Fin 3) :
    childCube Q a ∈ descendantsAtDepth Q 1 := by
  rw [descendantsAtDepth_one]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ a)

private theorem oscillationLE_leafCube (F W : TriadicCube d → ℝ) : ∀ (n : ℕ) (Q : TriadicCube d),
    (∀ j k, j + k = n → ∀ R ∈ descendantsAtDepth Q j,
      descendantsAverage R k (fun S ↦ (F S - descendantsAverage R k F) ^ 2) ≤
        descendantsAverage R k W) →
    RegularTree.OscillationLE n (fun x ↦ F (leafCube n Q x)) fun x ↦ W (leafCube n Q x)
  | 0, _, _ => trivial
  | n + 1, Q, h => by
    refine ⟨?_, fun a ↦ ?_⟩
    · have h0 := h 0 (n + 1) (zero_add _) Q (by simp [descendantsAtDepth])
      simpa only [descendantsAverage_eq_expect] using h0
    · rw [below_leafCube, below_leafCube]
      refine oscillationLE_leafCube F W n (childCube Q a) fun j k hjk R hR ↦ ?_
      exact h (1 + j) k (by omega) R (mem_descendantsAtDepth_add (childCube_mem Q a) hR)

/-- If the mean square oscillation of `F` over the depth-`k` descendants of every cube `R` of depth
`n - k` is at most the mean of `W`, and `F` has mean zero, then `‖F‖_q² ≤ 2·3^d q² ‖W‖_{q/2}` for
the normalized norms over the depth-`n` descendants of `Q`, for all `q ≥ 2`. -/
theorem descendantsAverage_rpow_le {n : ℕ} {Q : TriadicCube d} {F W : TriadicCube d → ℝ}
    (hW : ∀ S, 0 ≤ W S)
    (hosc : ∀ j k, j + k = n → ∀ R ∈ descendantsAtDepth Q j,
      descendantsAverage R k (fun S ↦ (F S - descendantsAverage R k F) ^ 2) ≤
        descendantsAverage R k W)
    (hF : descendantsAverage Q n F = 0) {q : ℝ} (hq : 2 ≤ q) :
    descendantsAverage Q n (fun S ↦ |F S| ^ q) ^ (2 / q) ≤
      2 * 3 ^ d * q ^ 2 * descendantsAverage Q n (fun S ↦ W S ^ (q / 2)) ^ (2 / q) := by
  rw [descendantsAverage_eq_expect] at hF ⊢
  rw [descendantsAverage_eq_expect]
  have h := RegularTree.expect_rpow_le (fun x ↦ hW (leafCube n Q x))
    (oscillationLE_leafCube F W n Q hosc) hF hq
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

end AnomalousScaling
