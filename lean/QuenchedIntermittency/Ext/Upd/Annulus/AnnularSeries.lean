module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import AnomalousScaling.Prelim.HomogModel.ErrorBounds

/-! # Summing weighted cell tails over annular layers -/

public section

open scoped ENNReal

namespace QuenchedIntermittency

/-- Exponential decay in a geometric scale absorbs the geometric count of
cells. The exponent at the initial scale is retained. -/
theorem weighted_exponential_series {p g x : ℝ} (hp : 1 < p) (hg : 0 ≤ g)
    (hx : 0 ≤ x) (hdecay : g ≤ Real.exp (x * Real.log p) / 2) :
    (∑' i : ℕ, ENNReal.ofReal (g ^ i * Real.exp (-(x * p ^ i)))) ≤
      ENNReal.ofReal (2 * Real.exp (-x)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hterm (i : ℕ) : g ^ i * Real.exp (-(x * p ^ i)) ≤
      Real.exp (-x) * (1 / 2 : ℝ) ^ i := by
    have hpow : 1 + (i : ℝ) * Real.log p ≤ p ^ i := by
      rw [add_comm 1]
      simpa only [Real.exp_nat_mul, Real.exp_log hp₀] using
        Real.add_one_le_exp ((i : ℝ) * Real.log p)
    have h₁ : Real.exp (-(x * p ^ i)) ≤ Real.exp (-x) * (Real.exp (-(x * Real.log p))) ^ i := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hpow hx])
    refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hg _)).trans ?_
    have h₂ : g * Real.exp (-(x * Real.log p)) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).2
      linarith only [hdecay]
    calc
      _ = Real.exp (-x) * (g * Real.exp (-(x * Real.log p))) ^ i := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hg (Real.exp_pos _).le) h₂ _) (Real.exp_pos _).le
  refine (ENNReal.tsum_le_tsum (fun i ↦ ENNReal.ofReal_le_ofReal (hterm i))).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (Real.exp (-x))),
    tsum_mul_left, tsum_geometric_two, mul_comm]

/-- Over the range where a geometric threshold has yet to reach its cutoff,
an inverse-intensity exponential absorbs the increasing cell count. -/
theorem weighted_truncated_exponential_series {p g A a : ℝ} (hp : 1 < p)
    (hg : 0 ≤ g) (hA : 0 < A) (ha : 0 < a) (m : ℕ) (hm : g ≤ p ^ m / 2)
    {γ : ℝ} (hγ : 0 < γ) :
    (∑' i : ℕ, if p ^ i ≤ A / γ then ENNReal.ofReal (g ^ i * Real.exp (-(a / γ))) else 0) ≤
      ENNReal.ofReal (2 * A ^ m * (m.factorial : ℝ) * ((a / 2)⁻¹) ^ m *
        Real.exp (-((a / 2) / γ))) := by
  have hp₀ : 0 ≤ p := (zero_lt_one.trans hp).le
  let c := a / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  let B := A ^ m * (m.factorial : ℝ) * c⁻¹ ^ m * Real.exp (-(c / γ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hterm (i : ℕ) : (if p ^ i ≤ A / γ then
        ENNReal.ofReal (g ^ i * Real.exp (-(a / γ))) else 0) ≤ ENNReal.ofReal (B * (1 / 2 : ℝ)^i) := by
    split_ifs with hi
    · apply ENNReal.ofReal_le_ofReal
      have hpow : g ^ i ≤ (A / γ) ^ m * (1 / 2 : ℝ) ^ i := by
        have h₁ := pow_le_pow_left₀ hg hm i
        rw [div_eq_mul_inv, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul] at h₁
        rw [one_div]
        exact h₁.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hp₀ _) hi m)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) _))
      have hce := AnomalousScaling.Prelim.homog_exp_neg_inv_le hc hγ m
      have he : Real.exp (-(a / γ)) = Real.exp (-(c * γ⁻¹)) * Real.exp (-(c / γ)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [c]
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [he]
      refine (mul_le_mul hpow (mul_le_mul_of_nonneg_right hce (Real.exp_pos _).le)
        (by positivity) (by positivity)).trans_eq ?_
      dsimp only [B]
      have hcancel : (A / γ) ^ m * (c⁻¹ * γ) ^ m = A ^ m * c⁻¹ ^ m := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        field_simp
      calc
        _ = ((A / γ) ^ m * (c⁻¹ * γ) ^ m) * (m.factorial : ℝ) *
            Real.exp (-(c / γ)) * (1 / 2 : ℝ) ^ i := by ring
        _ = _ := by rw [hcancel]; ring
    · exact bot_le
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B),
    tsum_mul_left, tsum_geometric_two]
  congr 1
  dsimp only [B]
  ring

end QuenchedIntermittency
