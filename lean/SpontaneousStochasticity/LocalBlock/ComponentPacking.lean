module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Indexing the basis and the two Dirichlet remainders together -/

public section

namespace SpontaneousStochasticity.LocalBlock

/-- Extend the list of basis coefficients by one coefficient for each
remainder. -/
@[expose] def localBlock_componentWeight {d : ℕ} (p : Fin d → ℝ) : Fin d ⊕ Fin 2 → ℝ :=
  Sum.elim p (fun _ => 1)

/-- The sum of the basis components and the two remainders. -/
theorem localBlock_component_sum {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Fin d → ℝ) (v : Fin d → E) (η w : E) :
    (∑ i : Fin d ⊕ Fin 2, localBlock_componentWeight p i •
      Sum.elim v (fun a : Fin 2 => if a = 0 then η else w) i) =
      (∑ i, p i • v i) + η + w := by
  rw [Fintype.sum_sum_type]
  simp [localBlock_componentWeight, Fin.sum_univ_two, add_assoc]

/-- Selecting only the basis recovers the original affine combination. -/
theorem localBlock_component_basis_sum {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Fin d → ℝ) (v : Fin d → E) (η w : E) :
    (∑ i ∈ (Finset.univ : Finset (Fin d ⊕ Fin 2)).filter (fun i => i.isLeft),
      localBlock_componentWeight p i • Sum.elim v (fun a : Fin 2 => if a = 0 then η else w) i) =
      ∑ i, p i • v i := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp [localBlock_componentWeight]

/-- The basis contribution in the error estimate is weighted by the
sum of the absolute basis coefficients. -/
theorem localBlock_component_basis_size {d : ℕ} (p : Fin d → ℝ) (A D : ℝ) :
    (∑ i ∈ (Finset.univ : Finset (Fin d ⊕ Fin 2)).filter (fun i => i.isLeft),
      |localBlock_componentWeight p i| * Sum.elim (fun _ => A) (fun _ => D) i) =
      (∑ i, |p i|) * A := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_mul]
  simp [localBlock_componentWeight]

/-- The two remainders have unweighted pair norm. -/
theorem localBlock_component_remainder_size {d : ℕ} (p : Fin d → ℝ) (A D : ℝ) :
    (∑ i ∈ (Finset.univ : Finset (Fin d ⊕ Fin 2)).filter (fun i => !i.isLeft),
      |localBlock_componentWeight p i| * Sum.elim (fun _ => A) (fun _ => D) i) = 2 * D := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp [localBlock_componentWeight]

end SpontaneousStochasticity.LocalBlock
