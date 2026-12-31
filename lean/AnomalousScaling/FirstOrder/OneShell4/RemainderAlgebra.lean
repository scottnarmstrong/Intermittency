module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Collecting the band remainder

The contributions from the error terms of the two chains, the affine
mismatch in the child, the band drift and the third forcing terms of
AZ 13:377 all fit the remainder in (e.fo.rem).
-/

public section

namespace AnomalousScaling.FirstOrder

/-- The arithmetic of AZ 13:406. Here `S` is the sum of the scale errors,
`Z` is the shell maximum, `ξ` is the size of the child datum and `T` is the
norm of its fresh matrix. -/
theorem oneShell_band_remainder_algebra {γ h S Z ξ T : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hh : 1 ≤ h) (hS : 0 ≤ S) (hZ : 0 ≤ Z) (hξ : 0 ≤ ξ) (hT : 0 ≤ T) :
    let a := √γ * Z
    let b := 1 + ξ
    let W := γ ^ (-(1 / 128) : ℝ)
    let Y := 1 + W * S
    let X := (1 + Z) ^ 3 * b ^ 3 * (1 + (√γ)⁻¹ * T)
    h * a * b * Y * S + W * a * b * S + h * a * (b * S + T) +
      W * h * a ^ 2 * b + h ^ 2 * a ^ 2 * b * Y ≤
      6 * γ ^ (1 / 2 - 1 / 128 : ℝ) * h ^ 4 * X * Y ^ 2 * (S + √γ) := by
  intro a b W Y X
  let G := √γ
  let P := 1 + G⁻¹ * T
  have hG : 0 < G := Real.sqrt_pos.2 hγ
  have hW : 1 ≤ W := by
    dsimp only [W]
    exact (Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by norm_num : -(1 / 128 : ℝ) ≤ 0)).trans_eq' (Real.rpow_zero _)
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hY : 1 ≤ Y := le_add_of_nonneg_right (mul_nonneg hW₀ hS)
  have hb : 1 ≤ b := le_add_of_nonneg_right hξ
  have hP : 1 ≤ P := le_add_of_nonneg_right (mul_nonneg (inv_pos.2 hG).le hT)
  have hZ1 : 1 ≤ 1 + Z := le_add_of_nonneg_right hZ
  have hZ2 : Z ^ 2 ≤ (1 + Z) ^ 3 :=
    (pow_le_pow_left₀ hZ (le_add_of_nonneg_left zero_le_one) 2).trans (pow_le_pow_right₀ hZ1 (by decide))
  have hZ3 : Z ≤ (1 + Z) ^ 3 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hZ1 (by decide))
  have hb3 : b ≤ b ^ 3 := le_self_pow₀ hb (by decide)
  have hX₁ : Z * b ≤ X := by
    refine (mul_le_mul hZ3 hb3 (zero_le_one.trans hb) (pow_nonneg (by positivity) _)).trans ?_
    exact le_mul_of_one_le_right (by positivity) hP
  have hX₂ : Z ^ 2 * b ≤ X := by
    refine (mul_le_mul hZ2 hb3 (zero_le_one.trans hb) (pow_nonneg (by positivity) _)).trans ?_
    exact le_mul_of_one_le_right (by positivity) hP
  have hXP : Z * P ≤ X := by
    calc
      _ ≤ (1 + Z) ^ 3 * P := mul_le_mul_of_nonneg_right hZ3 (zero_le_one.trans hP)
      _ ≤ _ := by
        dsimp only [X]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
          (zero_le_one.trans hP)
  have hT' : T ≤ G * P := by
    dsimp only [P]
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul]
    exact le_add_of_nonneg_left hG.le
  let R := G * W * h ^ 4 * X * Y ^ 2 * (S + G)
  have hbase : ∀ (c : ℝ), 0 ≤ c → c ≤ X → ∀ (u v w : ℝ), 0 ≤ u → 0 ≤ v →
      u ≤ h ^ 4 → v ≤ Y ^ 2 → w ≤ S + G → 0 ≤ w →
      G * W * u * c * v * w ≤ R := by
    intro c hc hcx u v w hu hv hhu hyv hw hw₀
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hhu (by positivity))
      hcx hc (by positivity)) hyv hv (by positivity)) hw hw₀ (by positivity)
  have hh₁ : h ≤ h ^ 4 := le_self_pow₀ hh (by decide)
  have hh₂ : h ^ 2 ≤ h ^ 4 := pow_le_pow_right₀ hh (by decide)
  have hY' : Y ≤ Y ^ 2 := le_self_pow₀ hY (by decide)
  have hS' : S ≤ S + G := le_add_of_nonneg_right hG.le
  have hG' : G ≤ S + G := le_add_of_nonneg_left hS
  have h₁ : h * a * b * Y * S ≤ R := by
    refine le_trans ?_ (hbase (Z * b) (by positivity) hX₁ h Y S (by positivity)
      (zero_le_one.trans hY) hh₁ hY' hS' hS)
    dsimp only [a, G]
    nlinarith only [mul_nonneg (sub_nonneg.2 hW)
      (show 0 ≤ √γ * h * Z * b * Y * S by positivity)]
  have h₂ : W * a * b * S ≤ R := by
    refine le_trans ?_ (hbase (Z * b) (by positivity) hX₁ 1 1 S zero_le_one zero_le_one
      (one_le_pow₀ hh) (one_le_pow₀ hY) hS' hS)
    dsimp only [a, G]
    ring_nf
    exact le_rfl
  have h₃ : h * a * (b * S) ≤ R := by
    refine le_trans ?_ (hbase (Z * b) (by positivity) hX₁ h 1 S (by positivity) zero_le_one
      hh₁ (one_le_pow₀ hY) hS' hS)
    dsimp only [a, G]
    nlinarith only [mul_nonneg (sub_nonneg.2 hW) (show 0 ≤ h * √γ * Z * b * S by positivity)]
  have h₄ : h * a * T ≤ R := by
    refine (mul_le_mul_of_nonneg_left hT' (by dsimp only [a]; positivity)).trans ?_
    refine le_trans ?_ (hbase (Z * P) (mul_nonneg hZ (zero_le_one.trans hP)) hXP h 1 G
      (by positivity) zero_le_one hh₁ (one_le_pow₀ hY) hG' hG.le)
    dsimp only [a, G]
    nlinarith only [mul_nonneg (sub_nonneg.2 hW) (show 0 ≤ h * √γ * Z * (√γ * P) by positivity)]
  have h₅ : W * h * a ^ 2 * b ≤ R := by
    refine le_trans ?_ (hbase (Z ^ 2 * b) (by positivity) hX₂ h 1 G (by positivity) zero_le_one
      hh₁ (one_le_pow₀ hY) hG' hG.le)
    dsimp only [a, G]
    ring_nf
    exact le_rfl
  have h₆ : h ^ 2 * a ^ 2 * b * Y ≤ R := by
    refine le_trans ?_ (hbase (Z ^ 2 * b) (by positivity) hX₂ (h ^ 2) Y G (sq_nonneg _)
      (zero_le_one.trans hY) hh₂ hY' hG' hG.le)
    dsimp only [a, G]
    nlinarith only [mul_nonneg (sub_nonneg.2 hW) (show 0 ≤ h ^ 2 * (√γ * Z) ^ 2 * b * Y by positivity)]
  have hpow : G * W = γ ^ (1 / 2 - 1 / 128 : ℝ) := by
    dsimp only [G, W]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hγ, sub_eq_add_neg]
  have hfinal : h * a * b * Y * S + W * a * b * S + h * a * (b * S + T) +
      W * h * a ^ 2 * b + h ^ 2 * a ^ 2 * b * Y ≤ 6 * R := by
    rw [mul_add]
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆]
  refine hfinal.trans_eq ?_
  dsimp only [R]
  rw [hpow]
  ring

end AnomalousScaling.FirstOrder
