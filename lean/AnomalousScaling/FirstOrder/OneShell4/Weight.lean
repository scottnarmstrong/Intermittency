module

public import AnomalousScaling.FirstOrder.OneShell12.Weights
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Finset.Basic

/-!
# Summing the intermediate-band profiles

The shell is at or below the child scale. The parent chain contributing to
AZ 13:385 starts at most six scales below that scale.
-/

public section

namespace AnomalousScaling.FirstOrder

/-- The sum in AZ 13:385 is bounded by the child-scale shell weight. -/
theorem sum_oneShell_band_profile_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (L m k : ℤ), k ≤ L →
      ∀ S : Finset ℤ, (∀ t ∈ S, L - 6 ≤ t) →
        ∑ t ∈ S, √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4) ≤
          C * oneShellWeight γ L m k := by
  let r : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have hr : 0 ≤ r := Real.rpow_nonneg zero_le_three _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let f (n : ℕ) : ℝ := (1 + n) * r ^ n
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hsum : Summable f := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r)
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr1)
    simpa only [f, add_mul, one_mul, pow_one] using (summable_geometric_of_lt_one hr hr1).add h
  let T := ∑' n, f n
  have hT : 0 < T := by
    have h0 := hsum.sum_le_tsum {0} (fun n _ ↦ hf n)
    apply zero_lt_one.trans_le
    simpa only [Finset.sum_singleton, f, Nat.cast_zero, add_zero, pow_zero, mul_one] using h0
  let B : ℝ := (3 : ℝ) ^ (6 / 4 : ℝ)
  refine ⟨B * T, mul_pos (Real.rpow_pos_of_pos three_pos _) hT, fun γ L m k hk S hS ↦ ?_⟩
  let g (t : ℤ) := (t - (L - 6)).toNat
  have hinj : Set.InjOn g ↑S := by
    intro x hx y hy hxy
    have hx' := hS x (Finset.mem_coe.1 hx)
    have hy' := hS y (Finset.mem_coe.1 hy)
    dsimp only [g] at hxy
    omega
  have hsum' : ∑ t ∈ S, f (g t) ≤ T := by
    classical
    rw [← Finset.sum_image (f := f) (g := g) (fun _ hx _ hy ↦ hinj hx hy)]
    exact hsum.sum_le_tsum _ (fun n _ ↦ hf n)
  have he (t : ℤ) (ht : t ∈ S) :
      √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4) ≤
        (B * oneShellWeight γ L m k) * f (g t) := by
    let a : ℝ := (L : ℝ) - k
    let b : ℝ := g t
    let n : ℝ := (t - k).toNat
    have ha : 0 ≤ a := sub_nonneg.2 (by exact_mod_cast hk)
    have hb : 0 ≤ b := Nat.cast_nonneg _
    have ht' := hS t ht
    have hna : n ≤ a + b := by
      change ((t - k).toNat : ℝ) ≤ (L : ℝ) - k + (g t : ℝ)
      exact_mod_cast (show ((t - k).toNat : ℤ) ≤ L - k + (g t : ℤ) by dsimp [g]; omega)
    have han : a + b - 6 ≤ n := by
      change (L : ℝ) - k + (g t : ℝ) - 6 ≤ ((t - k).toNat : ℝ)
      exact_mod_cast (show L - k + (g t : ℤ) - 6 ≤ ((t - k).toNat : ℤ) by dsimp [g]; omega)
    have hsqrt : √(1 + n) ≤ √(1 + a) * (1 + b) := by
      refine (Real.sqrt_le_sqrt (y := (1 + a) * (1 + b)) ?_).trans ?_
      · calc
          1 + n ≤ 1 + a + b := by linarith only [hna]
          _ ≤ (1 + a) * (1 + b) := by nlinarith only [mul_nonneg ha hb]
      · rw [Real.sqrt_mul (by positivity : 0 ≤ 1 + a)]
        exact mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_left (by positivity : 0 ≤ 1 + b)).2 (by nlinarith only [hb, sq_nonneg b]))
          (Real.sqrt_nonneg _)
    have hp : (3 : ℝ) ^ (-n / 4) ≤ B * (3 : ℝ) ^ (-a / 4) * r ^ g t := by
      dsimp only [B, r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      change -n / 4 ≤ 6 / 4 + -a / 4 + -(1 / 4) * b
      linarith only [han]
    rw [oneShellWeight, ite_eq_left hk]
    refine (mul_le_mul hsqrt hp (Real.rpow_nonneg zero_le_three _) (by positivity)).trans_eq ?_
    change √(1 + a) * (1 + b) * (B * (3 : ℝ) ^ (-a / 4) * r ^ g t) =
      B * (√(1 + a) * (3 : ℝ) ^ (-a / 4)) * ((1 + b) * r ^ g t)
    ring
  calc
    _ ≤ ∑ t ∈ S, (B * oneShellWeight γ L m k) * f (g t) :=
      Finset.sum_le_sum he
    _ ≤ (B * oneShellWeight γ L m k) * T := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left hsum'
      dsimp only [B, oneShellWeight]
      rw [ite_eq_left hk]
      positivity
    _ = _ := by ring

end AnomalousScaling.FirstOrder
