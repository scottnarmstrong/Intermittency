module

public import QuenchedIntermittency.Common.Rates.LogRate

/-! # Exact exponential rescaling of the extended-real log rates -/

public section

open scoped ENNReal

namespace QuenchedIntermittency

/-- At depth `k + 2`, multiplying a power of `x` by `3^(a (k + 2))`
shifts its logarithmic rate by `a`. -/
theorem qirough_log_scaled_power (k : ℕ) (a p : ℝ) (x : ℝ≥0∞) :
    ENNReal.log (ENNReal.ofReal ((3 : ℝ) ^ (a * ((k : ℝ) + 2))) * x ^ p) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) =
      (a : EReal) + (p : EReal) *
        (ENNReal.log x * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_ofReal_of_pos (by positivity),
    EReal.right_distrib_of_nonneg_of_ne_top (Common.qicommon_logRate_coeff_nonneg k)
      (EReal.coe_ne_top _), mul_assoc, ← EReal.coe_mul, Real.log_rpow (by norm_num)]
  congr 1
  field_simp

end QuenchedIntermittency
