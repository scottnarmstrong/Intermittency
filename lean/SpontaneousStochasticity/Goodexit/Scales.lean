module

public import Algsuperdiff.Section5.Support.AuxiliaryScale
public import Algsuperdiff.Section5.Support.LengthTimeScale

/-!
# Scales for fast cube exits

The exit profile and the diffusive time in Section 3 of the paper are the
existing ABK scales. The equations below express them in the paper's notation.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Algsuperdiff.Section5.Support

/-- The exit scale (b_{m,\nu}(t)) of the cube-exit estimate. -/
theorem exit_scale_eq (nu cstar gamma t : ℝ) (m : ℤ) :
    displacementMinScale nu cstar gamma t m =
      min ((3 : ℝ) ^ (2 * m) / (nu * t))
        ((gamma / cstar) ^ (1 / 2 : ℝ) *
          ((3 : ℝ) ^ ((2 - gamma) * (m : ℝ)) / t) ^ (1 / (1 - gamma))) := by
  rw [displacementMinScale, ← Real.rpow_intCast (3 : ℝ) m,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rw [mul_comm (m : ℝ), div_eq_mul_inv gamma, mul_comm gamma]
  simp only [one_div]

/-- At side length (3^n), the diffusive time is the squared side length
divided by the effective diffusivity profile. -/
theorem exit_diffusive_time_eq (nu cstar gamma : ℝ) (n : ℤ) :
    lengthTimeScale nu cstar gamma ((3 : ℝ) ^ n) =
      ((3 : ℝ) ^ n) ^ (2 : ℕ) /
        Real.sqrt (nu ^ (2 : ℕ) + cstar / gamma * (3 : ℝ) ^ (2 * gamma * (n : ℝ))) := by
  rw [lengthTimeScale, effectiveDiffusivity_three_zpow, div_eq_mul_inv cstar gamma]

end SpontaneousStochasticity.Goodexit
