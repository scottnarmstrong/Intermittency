module

public import SpontaneousStochasticity.Omit.WidthGap

/-! # The width loss in the comparison-field oscillation -/

public section

namespace SpontaneousStochasticity.Omit

open Interfaces.Omit

/-- On the full expansion cube the comparison Hessian bound scales
as at most `eps ^ 2 * gamma ^ 3`, as used in the affine pairing. -/
theorem omission_hessian_width (d : ℕ) (hd : 2 ≤ d) (Chom : ℝ)
    {eps gamma : ℝ} (heps : eps ∈ Set.Ioc 0 (1 / 2)) (hg : 0 < gamma) (hg₁ : gamma ≤ 1) (m : ℤ) :
    let n₂ := m + omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉
    let h₀ := omissionLowerWidth d Chom eps gamma
    (3 : ℝ) ^ (n₂ + 2 - m - h₀) * Real.sqrt gamma ≤ eps ^ 2 * gamma ^ 3 := by
  intro n₂ h₀
  have he₁ : eps ≤ 1 := heps.2.trans (by norm_num)
  have he := pow_le_pow_of_le_one heps.1.le he₁ (show 2 ≤ 8 * (d + 1) by omega)
  have hg' := pow_le_pow_of_le_one hg.le hg₁ (show 3 ≤ d + 1 by omega)
  calc
    _ ≤ (eps ^ (8 * (d + 1)) * gamma ^ (d + 1)) * Real.sqrt gamma :=
      mul_le_mul_of_nonneg_right (omission_width_gap d Chom heps.1 hg m).2 (Real.sqrt_nonneg _)
    _ ≤ eps ^ 2 * gamma ^ 3 :=
      (mul_le_of_le_one_right (mul_nonneg (pow_nonneg heps.1.le _) (pow_nonneg hg.le _))
        (Real.sqrt_le_one.mpr hg₁)).trans (mul_le_mul he hg' (pow_nonneg hg.le _) (sq_nonneg _))

end SpontaneousStochasticity.Omit
