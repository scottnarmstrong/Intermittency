module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.TwoLevel.Dipole.Representer
import AnomalousScaling.TwoLevel.Defs.Box

/-! # Dilation of cubes (09:4)

The cube `cube c n` is the sup-norm ball `Metric.ball c (3^n/2)`, so the dilation `x ↦ 3^m x` carries
`cube ((3^m)⁻¹ c) (n - m)` onto `cube c n`, and multiplies volumes by `3^{md}`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ}

/-- The cube `cube c n` is the sup-norm ball of radius `3^n / 2`. -/
theorem zcomp_cube_eq_ball (c : Vec d) (n : ℤ) : cube c n = Metric.ball c ((3 : ℝ) ^ n / 2) :=
  azDipole_cube_eq_ball c n

/-- `3^m • cube ((3^m)⁻¹ • c) (n - m) = cube c n`. -/
theorem zcomp_smul_cube (c : Vec d) (n m : ℤ) :
    (3 : ℝ) ^ m • cube ((3 ^ m : ℝ)⁻¹ • c) (n - m) = cube c n := by
  have hr : (3 : ℝ) ^ m ≠ 0 := (zpow_pos (by norm_num) m).ne'
  rw [cube, cube, azDipole_cube_eq_ball, azDipole_cube_eq_ball, smul_ball hr, smul_inv_smul₀ hr,
    Real.norm_of_nonneg (zpow_pos (by norm_num) m).le, zpow_sub₀ (by norm_num)]
  congr 1
  field_simp

/-- The volume of `cube c n` is `3^{md}` times that of `cube ((3^m)⁻¹ • c) (n - m)`. -/
theorem zcomp_volume_cube (c : Vec d) (n m : ℤ) :
    (volume (cube c n)).toReal =
      ((3 : ℝ) ^ m) ^ d * (volume (cube ((3 ^ m : ℝ)⁻¹ • c) (n - m))).toReal := by
  rw [chain_volume_cube, chain_volume_cube, ← mul_pow, zpow_sub₀ (by norm_num)]
  congr 1
  field_simp

/-- The dilation of a lattice point: `(3^m)⁻¹ • 3^n z = 3^{n-m} z`. -/
theorem zcomp_latticePt (n m : ℤ) (y : Fin d → ℤ) :
    ((3 : ℝ) ^ m)⁻¹ • latticePt n y = latticePt (n - m) y := by
  rw [latticePt, latticePt, smul_smul, zpow_sub₀ (by norm_num), div_eq_mul_inv, mul_comm]

end IntermittentField
