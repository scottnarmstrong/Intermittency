module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The scale `t = -log r_n` of the triadic cells (`12-spectra.tex:155, 163`). -/

public section

namespace MatrixChaos.Spectra

/-- The scale `t = -log (r / 3 ^ n)` of the cells at depth `n`. -/
@[expose] noncomputable def cellTime (r : ℝ) (n : ℕ) : ℝ := -Real.log r + n * Real.log 3

theorem exp_neg_cellTime {r : ℝ} (hr : 0 < r) (n : ℕ) : Real.exp (-cellTime r n) = r / 3 ^ n := by
  rw [cellTime, neg_add, neg_neg, Real.exp_add, Real.exp_log hr, Real.exp_neg, Real.exp_nat_mul,
    Real.exp_log (by norm_num), div_eq_mul_inv]

theorem rpow_cellSide {r : ℝ} (hr : 0 < r) (n : ℕ) (x : ℝ) :
    (r / 3 ^ n) ^ x = Real.exp (-x * cellTime r n) := by
  rw [← exp_neg_cellTime hr, ← Real.exp_mul]
  congr 1
  ring

theorem one_le_log_three : (1 : ℝ) ≤ Real.log 3 :=
  (Real.le_log_iff_exp_le (by norm_num)).2 (Real.exp_one_lt_d9.le.trans (by norm_num))

theorem natCast_le_cellTime {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (n : ℕ) :
    (n : ℝ) ≤ cellTime r n := by
  have h₁ := Real.log_nonpos hr.le hr1
  have h₂ := mul_le_mul_of_nonneg_left one_le_log_three (Nat.cast_nonneg (α := ℝ) n)
  rw [cellTime]
  linarith

/-- The inverse mesh `log 3 (n + 1)` of the nets bounds the scale up to a factor. -/
theorem cellTime_le_mesh {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (n : ℕ) :
    cellTime r n ≤ (-Real.log r + 1) * (Real.log 3 * ((n : ℝ) + 1)) := by
  have hl := one_le_log_three
  have hT : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr.le hr1)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : 1 ≤ Real.log 3 * ((n : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hl (by linarith)
  rw [cellTime]
  nlinarith only [mul_nonneg hT (sub_nonneg.2 hm), hl, hn]

end MatrixChaos.Spectra
