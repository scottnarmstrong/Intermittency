module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
import AnomalousScaling.Fresh.Vector.Pointwise

/-!
# Expansions of `|ζ + y|^p` at a unit vector

The inequalities of `AnomalousScaling.Fresh.Vector.Pointwise` written for vectors, as used in the proof of AZ,
Lemma 6.3 (`l.fr.vector`).
-/

public section

open Homogenization Homogenization.Book.Ch02

namespace AnomalousScaling.Fresh.Vector

variable {d : ℕ} {p : ℝ} {ζ : Vec d}

private theorem vecNorm_rpow_eq (x : Vec d) : vecNorm x ^ p = vecNormSq x ^ (p / 2) := by
  rw [← vecNorm_sq_eq_vecNormSq, ← Real.rpow_natCast_mul (vecNorm_nonneg x)]
  congr 1
  push_cast
  ring

private theorem vecNormSq_add_sub (x y : Vec d) :
    vecNormSq (x + y) = vecNormSq x + vecNormSq y + 2 * vecDot x y ∧
      vecNormSq (x - y) = vecNormSq x + vecNormSq y - 2 * vecDot x y := by
  simp only [vecNormSq, vecDot, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  constructor <;> exact Finset.sum_congr rfl fun _ _ => by ring

private theorem vecNorm_add_le_one_add (hζ : vecNorm ζ = 1) (y : Vec d) :
    vecNorm (ζ + y) ≤ 1 + vecNorm y :=
  (norm_add_le (WithLp.toLp 2 ζ) (WithLp.toLp 2 y)).trans_eq (congrArg (· + vecNorm y) hζ)

/-- `|ζ + y|^p ≤ e^{p |y|}` for a unit vector `ζ`. -/
theorem vecNorm_rpow_le_exp (hp : 0 ≤ p) (hζ : vecNorm ζ = 1) (y : Vec d) :
    vecNorm (ζ + y) ^ p ≤ Real.exp (p * vecNorm y) := by
  rw [mul_comm, Real.exp_mul]
  refine Real.rpow_le_rpow (vecNorm_nonneg _) ((vecNorm_add_le_one_add hζ y).trans ?_) hp
  linarith [Real.add_one_le_exp (vecNorm y)]

/-- The one-step expansion at `ζ + y` in the direction `z`, for `p ≥ 4`. -/
theorem abs_even_sub_le_high (hp : 4 ≤ p) (hζ : vecNorm ζ = 1) (y z : Vec d) :
    |(vecNorm (ζ + (y + z)) ^ p + vecNorm (ζ + (y + -z)) ^ p) / 2
        - (1 + (p / 2 * vecNorm z ^ 2 + p * (p - 2) / 2 * vecDot ζ z ^ 2))
          * vecNorm (ζ + y) ^ p|
      ≤ 3000 * p ^ 4 * (Real.exp (p * (vecNorm y + vecNorm z)) * vecNorm z ^ 4)
        + 14 * p ^ 2 * (vecNorm z ^ 2 * (vecNorm y * Real.exp (p * vecNorm y))) := by
  set q := p / 2 with hq
  have hq2 : 2 ≤ q := by linarith
  set w := ζ + y with hw
  set r := vecNorm y with hr
  set t := vecNorm z with ht
  have hr0 : 0 ≤ r := vecNorm_nonneg _
  have ht0 : 0 ≤ t := vecNorm_nonneg _
  have hc : vecNorm z ^ 2 = vecNormSq z := vecNorm_sq_eq_vecNormSq z
  have hc0 : 0 ≤ vecNormSq z := vecNormSq_nonneg z
  have hwr : vecNorm w ≤ 1 + r := vecNorm_add_le_one_add hζ y
  have ha : vecNormSq w ≤ (1 + r) ^ 2 := by
    rw [← vecNorm_sq_eq_vecNormSq]
    exact pow_le_pow_left₀ (vecNorm_nonneg _) hwr 2
  have hbw : |vecDot w z| ≤ vecNorm w * t := abs_vecDot_le_vecNorm_mul_vecNorm w z
  -- the fourth-order remainder
  have hN : vecNormSq w + vecNormSq z + 2 * |vecDot w z| ≤ (1 + r + t) ^ 2 := by
    have h1 := pow_le_pow_left₀ (add_nonneg (vecNorm_nonneg w) ht0)
      (add_le_add_left hwr t) 2
    rw [← vecNorm_sq_eq_vecNormSq, ← vecNorm_sq_eq_vecNormSq, ← ht]
    linarith
  have R1 := abs_even_rpow_sub_le_of_two_le hq2 (vecNormSq_nonneg w) hc0
    (sq_vecDot_le_vecNormSq_mul_vecNormSq w z) hN
  have hNexp : ((1 + r + t) ^ 2) ^ (q - 2) ≤ Real.exp (p * (r + t)) := by
    have h1 : (1 + r + t) ^ 2 ≤ Real.exp (2 * (r + t)) := by
      have h2 : 1 + r + t ≤ Real.exp (r + t) := by linarith [Real.add_one_le_exp (r + t)]
      refine (pow_le_pow_left₀ (by positivity) h2 2).trans_eq ?_
      rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    refine (Real.rpow_le_rpow (sq_nonneg _) h1 (by linarith)).trans ?_
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ r + t := add_nonneg hr0 ht0
    rw [hq]
    nlinarith
  -- the second-order term
  have hsum : vecDot w z = vecDot ζ z + vecDot y z := by
    simp only [hw, vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have h1a : |1 - vecNormSq w| ≤ r * (2 + r) := by
    have h1 : vecNormSq w = 1 + r ^ 2 + 2 * vecDot ζ y := by
      rw [hw, (vecNormSq_add_sub ζ y).1, ← vecNorm_sq_eq_vecNormSq,
        ← vecNorm_sq_eq_vecNormSq, hζ, one_pow]
    have h2 := abs_vecDot_le_vecNorm_mul_vecNorm ζ y
    rw [hζ, one_mul, ← hr, abs_le] at h2
    rw [h1, abs_le]
    constructor <;> nlinarith [sq_nonneg r]
  have hβ : vecDot ζ z ^ 2 ≤ vecNormSq z := by
    refine (sq_vecDot_le_vecNormSq_mul_vecNormSq ζ z).trans_eq ?_
    rw [← vecNorm_sq_eq_vecNormSq ζ, hζ, one_pow, one_mul]
  have hδ : vecDot y z ^ 2 ≤ r ^ 2 * vecNormSq z := by
    rw [hr, vecNorm_sq_eq_vecNormSq]
    exact sq_vecDot_le_vecNormSq_mul_vecNormSq y z
  have R2 := abs_secondOrder_sub_le hq2 (vecNormSq_nonneg w) hr0 ha h1a hβ hδ
  rw [← hsum] at R2
  have hrexp : ((1 + r) ^ 2) ^ (q - 2) * (1 + r) ^ 3 ≤ Real.exp (p * r) := by
    have h1 : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have h2 (n : ℕ) : (1 + r) ^ n ≤ Real.exp (n * r) :=
      (pow_le_pow_left₀ (by positivity) h1 n).trans_eq (Real.exp_nat_mul r n).symm
    refine (mul_le_mul (Real.rpow_le_rpow (sq_nonneg _) (h2 2) (by linarith)) (h2 3)
      (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [hq]
    push_cast
    linarith
  -- assembly
  have hf1 : vecNorm (ζ + (y + z)) ^ p
      = (vecNormSq w + vecNormSq z + 2 * vecDot w z) ^ q := by
    rw [vecNorm_rpow_eq, ← add_assoc, (vecNormSq_add_sub _ _).1]
  have hf2 : vecNorm (ζ + (y + -z)) ^ p
      = (vecNormSq w + vecNormSq z - 2 * vecDot w z) ^ q := by
    rw [vecNorm_rpow_eq, ← add_assoc, ← sub_eq_add_neg, (vecNormSq_add_sub _ _).2]
  have hθ1 : p / 2 * t ^ 2 + p * (p - 2) / 2 * vecDot ζ z ^ 2
      = q * vecNormSq z + 2 * q * (q - 1) * vecDot ζ z ^ 2 := by
    rw [hc, hq]
    ring
  rw [hf1, hf2, vecNorm_rpow_eq w, hθ1]
  have hqp : q ≤ p := by linarith
  have hq0 : 0 ≤ q := by linarith
  have B1 : 3000 * q ^ 4 * ((1 + r + t) ^ 2) ^ (q - 2) * vecNormSq z ^ 2
      ≤ 3000 * p ^ 4 * (Real.exp (p * (r + t)) * t ^ 4) := by
    have : t ^ 4 = vecNormSq z ^ 2 := by rw [← hc]; ring
    rw [this, ← mul_assoc]
    gcongr
  have B2 : 14 * q ^ 2 * vecNormSq z * r * ((1 + r) ^ 2) ^ (q - 2) * (1 + r) ^ 3
      ≤ 14 * p ^ 2 * (t ^ 2 * (r * Real.exp (p * r))) := by
    rw [hc]
    calc _ = 14 * q ^ 2 * (vecNormSq z * (r * (((1 + r) ^ 2) ^ (q - 2) * (1 + r) ^ 3))) := by
          ring
      _ ≤ _ := by gcongr
  refine le_trans (le_of_eq (congrArg _ ?_))
    ((abs_add_le _ _).trans (add_le_add (R1.trans B1) (R2.trans B2)))
  ring

/-- The expansion at the origin, for `1 ≤ p ≤ 4`. -/
theorem abs_even_sub_le_low_of_one_le (hp : 1 ≤ p) (hp4 : p ≤ 4) (hζ : vecNorm ζ = 1)
    (y : Vec d) :
    |(vecNorm (ζ + y) ^ p + vecNorm (ζ + -y) ^ p) / 2 - 1
        - (p / 2 * vecNorm y ^ 2 + p * (p - 2) / 2 * vecDot ζ y ^ 2)|
      ≤ 50000 * vecNorm y ^ 4 := by
  have h1 : vecNormSq ζ = 1 := by rw [← vecNorm_sq_eq_vecNormSq, hζ, one_pow]
  have hβ : vecDot ζ y ^ 2 ≤ vecNormSq y := by
    refine (sq_vecDot_le_vecNormSq_mul_vecNormSq ζ y).trans_eq ?_
    rw [h1, one_mul]
  have h := abs_even_rpow_sub_le_of_half_le (q := p / 2) (by linarith) (by linarith) hβ
  have h4 : vecNorm y ^ 4 = vecNormSq y ^ 2 := by rw [← vecNorm_sq_eq_vecNormSq]; ring
  rw [vecNorm_rpow_eq, vecNorm_rpow_eq, ← sub_eq_add_neg, (vecNormSq_add_sub _ _).1,
    (vecNormSq_add_sub _ _).2, h1, h4, vecNorm_sq_eq_vecNormSq]
  refine le_of_eq_of_le (congrArg _ ?_) h
  ring

theorem abs_even_sub_le_low (hp : 2 ≤ p) (hp4 : p ≤ 4) (hζ : vecNorm ζ = 1)
    (y : Vec d) :
    |(vecNorm (ζ + y) ^ p + vecNorm (ζ + -y) ^ p) / 2 - 1
        - (p / 2 * vecNorm y ^ 2 + p * (p - 2) / 2 * vecDot ζ y ^ 2)|
      ≤ 50000 * vecNorm y ^ 4 := by
  exact abs_even_sub_le_low_of_one_le (by linarith) hp4 hζ y

end AnomalousScaling.Fresh.Vector
