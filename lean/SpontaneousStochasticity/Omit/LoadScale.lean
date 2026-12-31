module

public import SpontaneousStochasticity.Omit.WidthGap

/-! # Scale losses in the load and moving-average estimates -/

public section

namespace SpontaneousStochasticity.Omit

open Interfaces.Omit

/-- The factor from the number of local Hölder boxes, after taking the
order-24 moment, is absorbed by the width gap at the large expansion box. -/
theorem omission_cover_factor_decay (d : ℕ) (Chom : ℝ) {eps gamma : ℝ}
    (heps : 0 < eps) (hg : 0 < gamma) (m : ℤ)
    (hn : m ≤ m + omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉) :
    let n₂ := m + omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉
    let h₀ := omissionLowerWidth d Chom eps gamma
    (3 : ℝ) ^ (n₂ + 2 - m - h₀) * (3 : ℝ) ^ ((d : ℝ) * (n₂ - m : ℤ) / 24) ≤
      (3 : ℝ) ^ (-(n₂ - m)) := by
  intro n₂ h₀
  rw [(omission_width_gap d Chom heps hg m).1, ← Real.rpow_intCast, ← Real.rpow_intCast,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  change (↑(-((d : ℤ) + 1) * (n₂ - m)) : ℝ) + (d : ℝ) * ↑(n₂ - m) / 24 ≤ ↑(-(n₂ - m))
  push_cast
  have hn' : 0 ≤ (n₂ - m : ℤ) := sub_nonneg.mpr hn
  have ht : 0 ≤ (d : ℝ) * ((n₂ : ℝ) - m) :=
    mul_nonneg (Nat.cast_nonneg d) (by exact_mod_cast hn')
  nlinarith only [ht]

/-- The smaller box side divided by the expansion scale is at most γ.
This is the factor used at sections/05-contraction.tex:268. -/
theorem omission_moving_box_ratio (Chom eps : ℝ) {gamma : ℝ} (hg : 0 < gamma) (m : ℤ) :
    let n₁ := m + omissionFirstWidth Chom eps
    let n₂ := n₁ + ⌈Real.log gamma⁻¹ / Real.log 3⌉
    (3 : ℝ) ^ (n₁ - n₂) ≤ gamma := by
  intro n₁ n₂
  rw [show n₁ - n₂ = -⌈Real.log gamma⁻¹ / Real.log 3⌉ by dsimp only [n₂]; omega]
  rw [← Real.log_le_log_iff (zpow_pos (by norm_num) _) hg, Real.log_zpow, Int.cast_neg]
  have h := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mp
    (Int.le_ceil (Real.log gamma⁻¹ / Real.log 3))
  rw [Real.log_inv] at h ⊢
  linarith only [h]

/-- The disorder ceiling in the upper-scale homogenization estimate
absorbs the first moving-average term at the required scale. -/
theorem omission_disorder_absorption {Chom E eps gamma : ℝ}
    (hChom : 1 ≤ Chom) (hE : 1 ≤ E) (heps : 0 < eps) (hg : 0 < gamma)
    (hsmall : gamma ≤ Chom⁻¹ * E⁻¹ ^ 2 * eps ^ 2) :
    gamma ≤ eps * Real.sqrt gamma := by
  have hChom0 : 0 ≤ Chom⁻¹ := inv_nonneg.mpr (zero_le_one.trans hChom)
  have hE0 : 0 ≤ E⁻¹ := inv_nonneg.mpr (zero_le_one.trans hE)
  have hc : Chom⁻¹ * E⁻¹ ^ 2 ≤ 1 := by
    refine (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hChom)).trans ?_
    exact pow_le_one₀ hE0 (inv_le_one_of_one_le₀ hE)
  have hγ : gamma ≤ eps ^ 2 := hsmall.trans (mul_le_of_le_one_left (sq_nonneg _) hc)
  have hs : Real.sqrt gamma ≤ eps :=
    (Real.sqrt_le_sqrt hγ).trans_eq (Real.sqrt_sq heps.le)
  calc
    gamma = Real.sqrt gamma * Real.sqrt gamma := (Real.mul_self_sqrt hg.le).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)

end SpontaneousStochasticity.Omit
