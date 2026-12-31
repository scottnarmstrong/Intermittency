module

public import Mathlib.Basic.Real.Basic

/-! # The finite-moment upper bound for the inverse-ellipticity expansion -/

public section

namespace AnomalousScaling.Root

/-- An order bounded by the inverse squared block-length cap satisfies the
corresponding one-scale moment cap. -/
theorem rootExpB_moment_mul_gamma_le {γ h q c : ℝ} (hγ : 0 < γ) (hh : 1 ≤ h) (hq : 0 ≤ q)
    (hcap : q ≤ c / (γ * h ^ 2)) : q * γ ≤ c := by
  have hh₂ : 1 ≤ h ^ 2 := one_le_pow₀ hh
  have h := (le_div_iff₀ (mul_pos hγ (zero_lt_one.trans_le hh₂))).1 hcap
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hγ.le hh₂) hq).trans h

end AnomalousScaling.Root
