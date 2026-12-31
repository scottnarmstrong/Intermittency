module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-! # Splitting the signed parent sum into the three contributions -/

public section

namespace SpontaneousStochasticity.LocalBlock

/-- The nonnegative matrix and remainder terms may be averaged over all
interior cells after bounding the other cells by their lower score. -/
theorem localBlock_parentGroupSum_le {ι : Type*} [DecidableEq ι] (A S : Finset ι) (hS : S ⊆ A)
    (I Y X : ι → ℝ) (G : Set ι) (c₀ c₁ c₂ : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hY : ∀ a, 0 ≤ Y a) (hX : ∀ a, 0 ≤ X a)
    (hc : ∀ a ∈ A, |I a| ≤ c₀ * Y a)
    (hg : ∀ a ∈ S, a ∈ G → |I a| ≤ c₁ * X a + c₂ * Y a) :
    (S.card : ℝ)⁻¹ * |∑ a ∈ A, I a| ≤
      c₀ * ((S.card : ℝ)⁻¹ * ∑ a ∈ A \ S, Y a) +
      c₀ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, Gᶜ.indicator Y a) +
      c₁ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, X a) +
      c₂ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, Y a) := by
  classical
  have hn : 0 ≤ (S.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hC (a : ι) (ha : a ∈ S) : |I a| ≤ c₀ * Gᶜ.indicator Y a + c₁ * X a + c₂ * Y a := by
    by_cases h : a ∈ G
    · rw [Set.indicator_of_notMem (show a ∉ Gᶜ from Set.notMem_compl_iff.mpr h), mul_zero, zero_add]
      exact hg a ha h
    · rw [Set.indicator_of_mem (show a ∈ Gᶜ from h)]
      exact (hc a (hS ha)).trans ((le_add_of_nonneg_right
        (add_nonneg (mul_nonneg hc₁ (hX a)) (mul_nonneg hc₂ (hY a)))).trans_eq (by ring))
  calc
    _ ≤ (S.card : ℝ)⁻¹ * ∑ a ∈ A, |I a| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hn
    _ = (S.card : ℝ)⁻¹ * ((∑ a ∈ A \ S, |I a|) + ∑ a ∈ S, |I a|) := by
      rw [Finset.sum_sdiff hS]
    _ ≤ (S.card : ℝ)⁻¹ * ((∑ a ∈ A \ S, c₀ * Y a) +
        ∑ a ∈ S, (c₀ * Gᶜ.indicator Y a + c₁ * X a + c₂ * Y a)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (Finset.sum_le_sum fun i hi => hc i (Finset.mem_sdiff.1 hi).1)
        (Finset.sum_le_sum hC)) hn
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [← Finset.mul_sum]
      ring

end SpontaneousStochasticity.LocalBlock
