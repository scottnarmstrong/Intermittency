module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Binomial coefficients in the chain estimate

The numerical bounds on the coefficients after expanding the fractional power
in AZ `sections/11-second-order.tex:249-253`.
-/

public section

namespace AnomalousScaling.SecondOrder

/-- Each of the two low-order terms at index `i` carries a summable geometric coefficient
(for every `p ≥ 1`). -/
theorem so_chain_low_binomial_of_one_le {m i : ℕ} {p u C γ : ℝ} (hm : (m : ℝ) ≤ p)
    (hu₁ : i ≤ u) (hu₂ : u < i + 1) (hu₃ : u ≤ p / 2)
    (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hp : 1 ≤ p)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1) :
    (m.choose i : ℝ) * (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u ≤ (1 / 2 : ℝ) ^ i := by
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hbase : C * Real.sqrt (max (2 * u) 1 * γ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (max_le (by linarith only [hu₃, hp₀]) (by linarith only [hp])) hγ)) hC).trans hsmall
  have hbase₀ : 0 ≤ C * Real.sqrt (max (2 * u) 1 * γ) := by positivity
  have hpow := Real.rpow_le_rpow_of_exponent_ge' hbase₀ hbase (Nat.cast_nonneg i) hu₁
  rw [Real.rpow_natCast] at hpow
  cases i with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero] at hpow ⊢
    exact hpow
  | succ i =>
    have hi : (1 : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast Nat.succ_pos i
    have hu₂' : u < (i + 1 : ℕ) + 1 := hu₂
    have hmax : max (2 * u) 1 ≤ (2 * ((i + 1 : ℕ) : ℝ)) ^ 2 := by
      apply max_le
      · nlinarith only [hu₂', hi, mul_nonneg (show 0 ≤ ((i + 1 : ℕ) : ℝ) - 1 by linarith)
          (show 0 ≤ ((i + 1 : ℕ) : ℝ) + 1 by linarith)]
      · nlinarith only [hi, sq_nonneg (((i + 1 : ℕ) : ℝ) - 1)]
    have hb : C * Real.sqrt (max (2 * u) 1 * γ) ≤ 2 * C * (i + 1 : ℕ) * Real.sqrt γ := by
      refine (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmax hγ)) hC).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    let j := i + 1
    have hchoose : (m.choose j : ℝ) ≤ p ^ j / (j.factorial : ℝ) :=
      (Nat.choose_le_pow_div j m).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm _) (Nat.cast_nonneg _))
    have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hfac := Real.pow_div_factorial_le_exp (j : ℝ) hj₀ j
    have he : Real.exp (j : ℝ) = Real.exp 1 ^ j := by rw [← Real.exp_nat_mul, mul_one]
    rw [he] at hfac
    have hfacpos : (0 : ℝ) < j.factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
    change (m.choose j : ℝ) * _ ≤ _
    calc
      _ ≤ (p ^ j / (j.factorial : ℝ)) * (2 * C * j * Real.sqrt γ) ^ j :=
        mul_le_mul hchoose (hpow.trans (pow_le_pow_left₀ hbase₀ hb _)) (Real.rpow_nonneg hbase₀ _)
          (div_nonneg (pow_nonneg hp₀ _) hfacpos.le)
      _ = (2 * C * p * Real.sqrt γ) ^ j * ((j : ℝ) ^ j / j.factorial) := by
        simp only [div_eq_mul_inv, mul_pow]
        ring
      _ ≤ (2 * C * p * Real.sqrt γ) ^ j * Real.exp 1 ^ j :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
      _ ≤ _ := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        linarith only [hexp]

/-- Each of the two low-order terms at index `i` carries a summable geometric coefficient. -/
theorem so_chain_low_binomial_le {m i : ℕ} {p u C γ : ℝ} (hm : (m : ℝ) ≤ p)
    (hu₁ : i ≤ u) (hu₂ : u < i + 1) (hu₃ : u ≤ p / 2)
    (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hp : 2 ≤ p)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1) :
    (m.choose i : ℝ) * (C * Real.sqrt (max (2 * u) 1 * γ)) ^ u ≤ (1 / 2 : ℝ) ^ i :=
  so_chain_low_binomial_of_one_le hm hu₁ hu₂ hu₃ hC hγ (one_le_two.trans hp) hsmall hexp

/-- The uniform upper bound for the sum of the high-order coefficients (for every `p ≥ 1`). -/
theorem so_chain_high_binomial_of_one_le {p C γ : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hsmall : 128 * C * Real.sqrt (p * γ) ≤ 1) :
    2 * p * (2 : ℝ) ^ p * (2 * C * Real.sqrt (p * γ)) ^ (p / 2) ≤ 1 := by
  have hp₀ : 0 ≤ p / 2 := by linarith only [hp]
  have hb : 8 * C * Real.sqrt (p * γ) ≤ 1 / 16 := by linarith only [hsmall]
  have h2p : 1 + p ≤ (2 : ℝ) ^ p := by
    have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hp
    simpa only [mul_one, show (1 : ℝ) + 1 = 2 by norm_num] using this
  have hc : 2 * p ≤ (16 : ℝ) ^ (p / 2) :=
    calc 2 * p ≤ (1 + p) ^ 2 := by nlinarith only [sq_nonneg (1 - p)]
      _ ≤ ((2 : ℝ) ^ p) ^ 2 := pow_le_pow_left₀ (by linarith only [hp]) h2p 2
      _ = (16 : ℝ) ^ (p / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        ring
  calc
    _ = 2 * p * (8 * C * Real.sqrt (p * γ)) ^ (p / 2) := by
      rw [show (2 : ℝ) ^ p = 4 ^ (p / 2) by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num [Real.rpow_two],
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * (p / 2) = p by ring],
        mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity)]
      congr 2
      ring
    _ ≤ 2 * p * (1 / 16 : ℝ) ^ (p / 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb hp₀) (by positivity)
    _ ≤ 1 := (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (by norm_num : (0 : ℝ) ≤ 1 / 16),
        show (16 : ℝ) * (1 / 16) = 1 by norm_num, Real.one_rpow])

/-- The uniform upper bound for the sum of the high-order coefficients. -/
theorem so_chain_high_binomial_le {p C γ : ℝ} (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hsmall : 128 * C * Real.sqrt (p * γ) ≤ 1) :
    2 * p * (2 : ℝ) ^ p * (2 * C * Real.sqrt (p * γ)) ^ (p / 2) ≤ 1 :=
  so_chain_high_binomial_of_one_le (one_le_two.trans hp) hC hsmall

end AnomalousScaling.SecondOrder
