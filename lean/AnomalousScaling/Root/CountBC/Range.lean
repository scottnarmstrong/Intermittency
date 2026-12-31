module

public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Common.Range.Arithmetic

/-! # The chain order bound (AZ, sections/07-root.tex:14–19). -/

public section

namespace AnomalousScaling.Root

/-- The order bound of the AZ range implies pγ ≤ √γ. -/
theorem count_gamma_mul_p_le_of_one_le {κ c γ₀ γ p : ℝ} {h : ℕ}
    (hr : (γ, p) ∈ pressureRange κ c γ₀) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hh : (h : ℤ) = blockLength κ γ) (hh₁ : 1 ≤ h) :
    p * γ ≤ Real.sqrt γ := by
  have hγ : 0 < γ := hr.1
  have hh₀ : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh₁
  have hp := hr.2.2.2
  change p ≤ c * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) at hp
  rw [← hh, Int.cast_natCast, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (mul_pos hr.1 hh₀))] at hp
  have hsq := pow_le_pow_left₀ (by have := hr.2.2.1; positivity : 0 ≤ p * Real.sqrt (γ * h)) hp 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at hsq
  exact (Range.mul_gamma_le_range hr.1.le (by omega) hc hc' hsq).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hh' (by norm_num)))

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem count_gamma_mul_p_le {κ c γ₀ γ p : ℝ} {h : ℕ}
    (hr : (γ, p) ∈ admissibleRange κ c γ₀) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hh : (h : ℤ) = blockLength κ γ) (hh₁ : 1 ≤ h) :
    p * γ ≤ Real.sqrt γ := by
  exact count_gamma_mul_p_le_of_one_le (admissibleRange_subset_pressureRange κ c γ₀ hr) hc hc' hh hh₁

end AnomalousScaling.Root
