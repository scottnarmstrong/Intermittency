module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The scales of the surface tests (Section 7.2)

For a cell `I` of scale `-m`, `sections/07-levels.tex:38` tests the field with the cutoff
`l̄ = -m - ⌈log₃(2000 d (m+1))⌉` on boxes of scale `v = l̄ - ⌈6 log₃(m+1)⌉`. The powers of `3` at these scales are
compared here with powers of `m + 1`.
-/

public section

namespace ScalarMultifractal.Levels.Surfaces

/-- `l̄ = -m - ⌈log₃(2000 d (m+1))⌉`, the cutoff of the surface tests. -/
@[expose] noncomputable def testCutoff (d m : ℕ) : ℤ := -(m : ℤ) - ⌈Real.logb 3 (2000 * d * (m + 1))⌉

/-- `v = l̄ - ⌈6 log₃(m+1)⌉`, the scale of the covering boxes. -/
@[expose] noncomputable def boxScale (d m : ℕ) : ℤ := testCutoff d m - ⌈6 * Real.logb 3 (m + 1)⌉

private theorem logb_nonneg' (m : ℕ) : 0 ≤ Real.logb 3 ((m : ℝ) + 1) :=
  Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])

private theorem three_rpow_logb {x : ℝ} (hx : 0 < x) : (3 : ℝ) ^ Real.logb 3 x = x :=
  Real.rpow_logb (by norm_num) (by norm_num) hx

private theorem three_rpow_six_logb (m : ℕ) : (3 : ℝ) ^ (6 * Real.logb 3 ((m : ℝ) + 1)) = ((m : ℝ) + 1) ^ 6 := by
  have h : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [mul_comm, Real.rpow_mul (by norm_num), three_rpow_logb h]
  exact Real.rpow_ofNat _ 6

variable {d : ℕ}

theorem logb_le_testCutoff_sub_boxScale (d m : ℕ) :
    6 * Real.logb 3 ((m : ℝ) + 1) ≤ (testCutoff d m : ℝ) - boxScale d m := by
  rw [boxScale]
  push_cast
  linarith [Int.le_ceil (6 * Real.logb 3 ((m : ℝ) + 1))]

theorem boxScale_le (d m : ℕ) : boxScale d m ≤ testCutoff d m := by
  have := logb_le_testCutoff_sub_boxScale d m
  have h := logb_nonneg' m
  exact_mod_cast (by linarith : (boxScale d m : ℝ) ≤ testCutoff d m)

theorem testCutoff_add_two_le (hd : 1 ≤ d) (m : ℕ) : testCutoff d m + 2 ≤ -(m : ℤ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h : (2 : ℝ) ≤ Real.logb 3 (2000 * d * (m + 1)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ d * (m + 1) := one_le_mul_of_one_le_of_one_le hd' (by linarith [Nat.cast_nonneg (α := ℝ) m])
    norm_num
    linarith
  have h2 : (2 : ℤ) ≤ ⌈Real.logb 3 (2000 * d * (m + 1))⌉ := by
    exact_mod_cast h.trans (Int.le_ceil _)
  rw [testCutoff]
  omega

/-- `2000 d (m+1) 3^l̄ ≤ 3^{-m}`. -/
theorem zpow_testCutoff_le (hd : 1 ≤ d) (m : ℕ) :
    2000 * d * (m + 1) * (3 : ℝ) ^ testCutoff d m ≤ (3 : ℝ) ^ (-(m : ℤ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < 2000 * d * (m + 1) := by positivity
  calc 2000 * d * (m + 1) * (3 : ℝ) ^ testCutoff d m
      = (3 : ℝ) ^ Real.logb 3 (2000 * d * (m + 1)) * (3 : ℝ) ^ (testCutoff d m : ℝ) := by
        rw [three_rpow_logb h0, Real.rpow_intCast]
    _ = (3 : ℝ) ^ (Real.logb 3 (2000 * d * (m + 1)) + testCutoff d m) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (3 : ℝ) ^ ((-(m : ℤ) : ℤ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [testCutoff]
        push_cast
        linarith [Int.le_ceil (Real.logb 3 (2000 * d * ((m : ℝ) + 1)))]
    _ = _ := Real.rpow_intCast _ _

/-- `3^{-m-l̄} ≤ 6000 d (m+1)`. -/
theorem zpow_neg_sub_testCutoff_le (hd : 1 ≤ d) (m : ℕ) :
    (3 : ℝ) ^ (-(m : ℤ) - testCutoff d m) ≤ 6000 * d * (m + 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < 2000 * d * (m + 1) := by positivity
  rw [← Real.rpow_intCast]
  calc (3 : ℝ) ^ ((-(m : ℤ) - testCutoff d m : ℤ) : ℝ)
      ≤ (3 : ℝ) ^ (Real.logb 3 (2000 * d * (m + 1)) + 1) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [testCutoff]
        push_cast
        linarith [Int.ceil_lt_add_one (Real.logb 3 (2000 * d * ((m : ℝ) + 1)))]
    _ = _ := by rw [Real.rpow_add (by norm_num), three_rpow_logb h0, Real.rpow_one]; ring

/-- `3^{-m-v} ≤ 18000 d (m+1)⁷`. -/
theorem zpow_neg_sub_boxScale_le (hd : 1 ≤ d) (m : ℕ) :
    (3 : ℝ) ^ (-(m : ℤ) - boxScale d m) ≤ 18000 * d * ((m : ℝ) + 1) ^ 7 := by
  have h1 : (3 : ℝ) ^ (testCutoff d m - boxScale d m) ≤ 3 * ((m : ℝ) + 1) ^ 6 := by
    rw [← three_rpow_six_logb, ← Real.rpow_intCast]
    calc (3 : ℝ) ^ ((testCutoff d m - boxScale d m : ℤ) : ℝ) ≤ (3 : ℝ) ^ (1 + 6 * Real.logb 3 ((m : ℝ) + 1)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [boxScale]
          push_cast
          linarith [Int.ceil_lt_add_one (6 * Real.logb 3 ((m : ℝ) + 1))]
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  calc (3 : ℝ) ^ (-(m : ℤ) - boxScale d m)
      = (3 : ℝ) ^ (-(m : ℤ) - testCutoff d m) * (3 : ℝ) ^ (testCutoff d m - boxScale d m) := by
        rw [← zpow_add₀ (by norm_num)]
        congr 1
        ring
    _ ≤ (6000 * d * (m + 1)) * (3 * ((m : ℝ) + 1) ^ 6) :=
        mul_le_mul (zpow_neg_sub_testCutoff_le hd m) h1 (by positivity) (by positivity)
    _ = _ := by ring

end ScalarMultifractal.Levels.Surfaces
