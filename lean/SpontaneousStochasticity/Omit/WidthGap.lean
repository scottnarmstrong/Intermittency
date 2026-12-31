module

public import SpontaneousStochasticity.Interfaces.Omit

/-! # The separation of the two comparison scales from the omitted shells -/

public section

namespace SpontaneousStochasticity.Omit

open Interfaces.Omit

private theorem three_zpow_neg_le_of_log_le {r : ℝ} (hr : 0 < r) {n : ℤ}
    (h : -Real.log r ≤ (n : ℝ) * Real.log 3) : (3 : ℝ) ^ (-n) ≤ r := by
  apply (Real.log_le_log_iff (zpow_pos (by norm_num) _) hr).mp
  rw [Real.log_zpow, Int.cast_neg]
  linarith only [h]

private theorem omissionFirstWidth_decay (Chom : ℝ) {eps : ℝ} (heps : 0 < eps) :
    (3 : ℝ) ^ (-omissionFirstWidth Chom eps) ≤ eps ^ (8 : ℕ) := by
  apply three_zpow_neg_le_of_log_le (pow_pos heps _)
  let t := 4 * Real.log (eps ^ (-2 : ℤ)) / Real.log 3
  have ht : ⌈t⌉ ≤ omissionFirstWidth Chom eps := by
    exact (le_max_right _ _).trans (le_add_of_nonneg_right (by norm_num))
  have ht' : t ≤ (omissionFirstWidth Chom eps : ℝ) :=
    (Int.le_ceil t).trans (by exact_mod_cast ht)
  have h := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mp ht'
  rw [Real.log_zpow] at h
  rw [Real.log_pow]
  norm_num at h ⊢
  linarith only [h]

private theorem omissionLogWidth_decay {gamma : ℝ} (hg : 0 < gamma) :
    (3 : ℝ) ^ (-⌈Real.log gamma⁻¹ / Real.log 3⌉ : ℤ) ≤ gamma := by
  apply three_zpow_neg_le_of_log_le hg
  rw [← Real.log_inv]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mp (Int.le_ceil _)

/-- The exact identity and upper bound in `sections/05-contraction.tex:193–196`. -/
theorem omission_width_gap (d : ℕ) (Chom : ℝ) {eps gamma : ℝ}
    (heps : 0 < eps) (hg : 0 < gamma) (m : ℤ) :
    let n₁ := m + omissionFirstWidth Chom eps
    let n₂ := n₁ + ⌈Real.log gamma⁻¹ / Real.log 3⌉
    let h₀ := omissionLowerWidth d Chom eps gamma
    (3 : ℝ) ^ (n₂ + 2 - m - h₀) = (3 : ℝ) ^ (-((d : ℤ) + 1) * (n₂ - m)) ∧
      (3 : ℝ) ^ (n₂ + 2 - m - h₀) ≤ eps ^ (8 * (d + 1)) * gamma ^ (d + 1) := by
  let h₁ := omissionFirstWidth Chom eps
  let k : ℤ := ⌈Real.log gamma⁻¹ / Real.log 3⌉
  let n₂ := m + h₁ + k
  let h₀ := omissionLowerWidth d Chom eps gamma
  change (3 : ℝ) ^ (n₂ + 2 - m - h₀) = (3 : ℝ) ^ (-((d : ℤ) + 1) * (n₂ - m)) ∧
    (3 : ℝ) ^ (n₂ + 2 - m - h₀) ≤ eps ^ (8 * (d + 1)) * gamma ^ (d + 1)
  have hn₂ : n₂ - m = h₁ + k := by dsimp [n₂]; ring
  have hexp : n₂ + 2 - m - h₀ = -((d : ℤ) + 1) * (n₂ - m) := by
    rw [show n₂ + 2 - m = n₂ - m + 2 by ring, hn₂]
    change h₁ + k + 2 - (((d : ℤ) + 2) * (h₁ + k) + 2) =
      -((d : ℤ) + 1) * (h₁ + k)
    ring
  refine ⟨congrArg ((3 : ℝ) ^ ·) hexp, ?_⟩
  have hbase : (3 : ℝ) ^ (-(h₁ + k)) ≤ eps ^ (8 : ℕ) * gamma := by
    rw [neg_add, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact mul_le_mul (omissionFirstWidth_decay Chom heps) (omissionLogWidth_decay hg)
      (zpow_nonneg (by norm_num) _) (pow_nonneg heps.le _)
  rw [hexp, hn₂, show -((d : ℤ) + 1) * (h₁ + k) =
    -(h₁ + k) * ((d + 1 : ℕ) : ℤ) by push_cast; ring, zpow_mul, zpow_natCast]
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (zpow_nonneg (by norm_num) _) hbase _

end SpontaneousStochasticity.Omit
