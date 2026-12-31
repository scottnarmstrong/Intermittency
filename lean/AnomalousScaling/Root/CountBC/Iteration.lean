module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Iterating count transfer

The finite iteration in AZ, sections/07-root.tex:439–443.
-/

public section

open scoped ENNReal BigOperators

namespace AnomalousScaling.Root

/-- Iterate the adjacent-window bounds. The common exponential can be
factored outside the sum because each omitted exponent is nonnegative. -/
theorem count_chain_iteration (b : ℕ) (X u r : ℕ → ℝ≥0∞) (e : ℕ → ℝ)
    (he : ∀ k < b, 0 ≤ e k)
    (hstep : ∀ k < b, X k ≤ ENNReal.ofReal (Real.exp (e k)) * (u k + r k * X (k + 1))) :
    X 0 ≤ ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range b, e k)) *
      ((∑ k ∈ Finset.range b, (∏ j ∈ Finset.range k, r j) * u k) +
        (∏ j ∈ Finset.range b, r j) * X b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := ih (fun k hk ↦ he k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    let P := ∏ j ∈ Finset.range b, r j
    let S := ∑ k ∈ Finset.range b, (∏ j ∈ Finset.range k, r j) * u k
    let E := ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range b, e j))
    let B := ENNReal.ofReal (Real.exp (e b))
    have hB : 1 ≤ B := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.one_le_exp (he b (Nat.lt_succ_self _)))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.prod_range_succ, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    change X 0 ≤ E * B * (S + P * u b + P * r b * X (b + 1))
    calc X 0 ≤ E * (S + P * X b) := h
      _ ≤ E * (S + P * (B * (u b + r b * X (b + 1)))) := by gcongr; exact hstep b (Nat.lt_succ_self _)
      _ = E * (S + B * (P * u b + P * r b * X (b + 1))) := by ring
      _ ≤ E * (B * S + B * (P * u b + P * r b * X (b + 1))) := by
        gcongr
        exact le_mul_of_one_le_left zero_le hB
      _ = _ := by ring

end AnomalousScaling.Root
