module

public import LagrangianIntermittency.Frozen.Defs.cellGradientSum
public import QuenchedIntermittency.Frozen.Defs.spatialAvg

/-! Proof of the theorem `QuenchedIntermittency.spatialAvg_eq_cellGradientSum` (`sections/01-statements.tex:49-54`). -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency

namespace QuenchedIntermittency.Provider

variable {d : ℕ}

theorem spatialAvg_eq_cellGradientSum (M : ABKModel d) (p : ℝ) (m n : ℤ) (hl : n + 2 ≤ m)
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    spatialAvg M p m n hl ξ ω =
      ((3 : ℝ) ^ (m - n)) ^ p * cellGradientSum M p m n ξ ω := by
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (m - n) := (zpow_pos (by norm_num) _).le
  have h3' : (0 : ℝ) ≤ (3 : ℝ) ^ (-(m - n)) := (zpow_pos (by norm_num) _).le
  have hone : ((3 : ℝ) ^ (m - n)) ^ p * ((3 : ℝ) ^ (-(m - n))) ^ p = 1 := by
    rw [← Real.mul_rpow h3 h3', ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel,
      zpow_zero, Real.one_rpow]
  unfold spatialAvg cellGradientSum cellAvg
  rw [mul_div_assoc', mul_finsum]
  congr 2
  funext y
  rw [Real.mul_rpow h3' (Book.Ch02.vecNorm_nonneg _), ← mul_assoc, hone, one_mul]

end QuenchedIntermittency.Provider
