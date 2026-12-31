module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import IntermittentField.Ext.Increments.Radius

/-! Two-sided exponent tolerances from bounds on triadic radius intervals. -/

public section

open Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- Uniform discrete estimates give uniform two-sided exponent tolerances at small radii. -/
theorem inc_physical_rate {ι : Type*} (F : ℝ → ι → ℝ≥0∞) (S : ℕ → ℝ≥0∞) {p ξ C : ℝ}
    (hp : 0 < p) (hξ : 0 < ξ) (hC : 0 < C) (hS : ∀ n, 0 < S n ∧ S n < ⊤)
    (hlim : Tendsto (fun n : ℕ ↦ Real.logb 3 (S n).toReal / ((n : ℝ) + 2)) atTop (𝓝 ξ))
    (hU : ∀ n : ℕ, 2 ≤ n → ∀ r : ℝ,
      (3 : ℝ) ^ (-((n : ℤ) + 2) - 1) ≤ r → r < (3 : ℝ) ^ (-((n : ℤ) + 2)) →
      ∀ i, F r i ≤ ENNReal.ofReal (C * r ^ p) * S n)
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r : ℝ,
      (3 : ℝ) ^ (-((n : ℤ) + 2) - 1) ≤ r → r < (3 : ℝ) ^ (-((n : ℤ) + 2)) →
      ∀ i, ENNReal.ofReal ((3 : ℝ) ^ ((ξ - ε) / p * ((n : ℝ) + 2))) ≤
        ENNReal.ofReal r⁻¹ * F r i ^ (1 / p : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → ∀ i,
      ENNReal.ofReal (r ^ (p - ξ + ε)) ≤ F r i ∧ F r i ≤ ENNReal.ofReal (r ^ (p - ξ - ε)) := by
  let η := min ε (ξ / 2)
  have hη : 0 < η := lt_min hε (by positivity)
  have hηξ : η ≤ ξ / 2 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  have hξa : 0 ≤ ξ - η := by linarith
  have hnR : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hshift : ∀ᶠ n : ℕ in atTop, ξ - η ≤ (η / 2) * ((n : ℝ) + 2) :=
    (hnR.const_mul_atTop (half_pos hη)).eventually_ge_atTop _
  obtain ⟨L, hL₀⟩ := eventually_atTop.1 ((hL (η / 2) (half_pos hη)).and
    ((inc_structure_upper_rate S hC hη hS hlim).and hshift))
  refine ⟨(3 : ℝ) ^ (-((max L 2 : ℕ) : ℤ) - 2), zpow_pos (by norm_num) _, fun r hr hrδ i ↦ ?_⟩
  have hr' : r < (3 : ℝ) ^ (-(((max L 2 : ℕ) : ℤ) + 2)) := by
    convert hrδ using 2
    ring
  obtain ⟨N, hN, hrlo, hrhi⟩ := inc_exists_radius_depth hr hr'
  let n := (N - 2).toNat
  have hnEq : N = (n : ℤ) + 2 := by omega
  have hnL : L ≤ n := by omega
  have hn₂ : 2 ≤ n := by omega
  rw [hnEq] at hrlo hrhi
  have hr₁ : r ≤ 1 := hrhi.le.trans ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
    (show -((n : ℤ) + 2) ≤ 0 by omega)).trans_eq (zpow_zero _))
  obtain ⟨Hlo, Hup, Hshift⟩ := hL₀ n hnL
  have H := mul_le_mul_right (Hlo r hrlo hrhi i) (ENNReal.ofReal r)
  have hinv : ENNReal.ofReal r * ENNReal.ofReal r⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
  rw [← mul_assoc, hinv, one_mul, ← ENNReal.ofReal_mul hr.le] at H
  have HP := ENNReal.rpow_le_rpow H hp.le
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, Real.mul_rpow hr.le (by positivity),
    ← Real.rpow_mul (by norm_num),
    show (ξ - η / 2) / p * ((n : ℝ) + 2) * p = (ξ - η / 2) * ((n : ℝ) + 2) by field_simp,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at HP
  obtain ⟨hpow₁, hpow₂⟩ := inc_radius_power_bounds hr hξa (by linarith : 0 ≤ ξ + η) hrlo hrhi.le
  have hcast : (((n : ℤ) + 2 : ℤ) : ℝ) = (n : ℝ) + 2 := by push_cast; rfl
  rw [hcast] at hpow₁ hpow₂
  constructor
  · apply le_trans _ HP
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ r ^ (p - (ξ - η)) :=
        Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith)
      _ ≤ r ^ p * (3 : ℝ) ^ ((ξ - η) * ((n : ℝ) + 2 + 1)) := hpow₁
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
        linarith only [Hshift]
  · refine (hU n hn₂ r hrlo hrhi i).trans ?_
    rw [mul_comm C, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_assoc]
    refine (mul_le_mul_right Hup _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    apply ENNReal.ofReal_le_ofReal
    exact hpow₂.trans (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith))

end IntermittentField
