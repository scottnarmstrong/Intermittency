module

public import Mathlib.Analysis.MeanInequalities

/-!
# A weighted Jensen/Hölder inequality for series in `[0, ∞]` (08:192-195)

`(∑ a_n x_n)^p ≤ (∑ a_n)^{p-1} ∑ a_n x_n^p`: the form of Minkowski's inequality used for the sum over the depths `j`.
-/

public section

open scoped ENNReal

namespace IntermittentField

theorem exosc_tsum_rpow_le {p : ℝ} (hp : 1 < p) (a x : ℕ → ℝ≥0∞) {τ : ℝ≥0∞} (hτ : ∑' n, a n ≤ τ) :
    (∑' n, a n * x n) ^ p ≤ τ ^ (p - 1) * ∑' n, a n * x n ^ p := by
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hqp := hpq.symm
  have hinv := hpq.inv_add_inv_eq_one
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hqp.pos
  have h1q : 1 / q = 1 - 1 / p := by rw [one_div, one_div]; linarith
  have h1p : 0 ≤ 1 / p := (one_div_pos.2 hp0).le
  have h1q0 : 0 ≤ 1 / q := (one_div_pos.2 hq0).le
  set S := ∑' n, a n * x n ^ p with hS
  have hN : ∀ N, ∑ n ∈ Finset.range N, a n * x n ≤ τ ^ (1 / q) * S ^ (1 / p) := by
    intro N
    have h := ENNReal.inner_le_Lp_mul_Lq (Finset.range N) (fun n ↦ a n ^ (1 / q))
      (fun n ↦ a n ^ (1 / p) * x n) hqp
    have e1 : ∀ n, a n ^ (1 / q) * (a n ^ (1 / p) * x n) = a n * x n := fun n ↦ by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ h1q0 h1p, show 1 / q + 1 / p = 1 by linarith,
        ENNReal.rpow_one]
    have e2 : ∀ n, (a n ^ (1 / q)) ^ q = a n := fun n ↦ by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    have e3 : ∀ n, (a n ^ (1 / p) * x n) ^ p = a n * x n ^ p := fun n ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one]
    simp only [e1, e2, e3] at h
    refine h.trans (mul_le_mul' (ENNReal.rpow_le_rpow ((ENNReal.sum_le_tsum _).trans hτ) h1q0)
      (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum _) h1p))
  have hT : ∑' n, a n * x n ≤ τ ^ (1 / q) * S ^ (1 / p) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hN
  calc (∑' n, a n * x n) ^ p ≤ (τ ^ (1 / q) * S ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hT hp0.le
    _ = τ ^ (p - 1) * S := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      congr 2
      rw [h1q]
      field_simp

end IntermittentField
