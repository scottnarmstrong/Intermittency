module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar bounds for smooth perturbations
-/

public section

namespace AnomalousScaling

/-- Two consecutive squared perturbation estimates with Young parameter
`δ / 4` give the desired coefficient of `δ`. -/
theorem perturb_compose_squared {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B δ X Y Z : ℝ}, 0 ≤ B → B ≤ 1 → 0 < δ → δ ≤ 1 → 0 ≤ Y →
      X ≤ (1 + δ / 4 + P * B) * Y + P * (δ / 4)⁻¹ * B ^ 2 →
      Z ≤ (1 + Q * B) ^ 2 * (1 + δ / 4) * X + (1 + (δ / 4)⁻¹) * (Q * B) ^ 2 →
      Z ≤ (1 + δ + C * B) * Y + C * δ⁻¹ * B ^ 2 := by
  let A := 2 * Q + Q ^ 2
  let C₁ := 2 * P + A * (2 + 2 * P)
  let C₂ := 8 * (1 + Q) ^ 2 * P + 5 * Q ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro B δ X Y Z hB hB₁ hδ hδ₁ hY hX hZ
  let p := 1 + δ / 4
  let t := (1 + Q * B) ^ 2 * p
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p ≤ 2 := by dsimp [p]; linarith
  have hp₂ : p ^ 2 ≤ 1 + δ := by
    have hδsq := mul_le_mul_of_nonneg_left hδ₁ hδ.le
    dsimp [p]
    nlinarith only [hδ.le, hδsq]
  have hBsq : B ^ 2 ≤ B := by nlinarith only [mul_le_mul_of_nonneg_left hB₁ hB]
  have hq : (1 + Q * B) ^ 2 ≤ 1 + A * B := by
    dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_left hBsq (sq_nonneg Q)]
  have ht : 0 ≤ t := mul_nonneg (sq_nonneg _) hp
  have ht' : t ≤ 2 * (1 + Q) ^ 2 := by
    dsimp only [t]
    rw [mul_comm]
    gcongr
    exact (mul_le_of_le_one_right hQ hB₁)
  have hc : t * (p + P * B) ≤ 1 + δ + C₁ * B := by
    have hu : p * (p + P * B) ≤ (1 + δ) + 2 * P * B := by
      have hh := mul_le_mul_of_nonneg_right hp' (mul_nonneg hP hB)
      nlinarith only [hp₂, hh]
    have hv : p * (p + P * B) ≤ 2 + 2 * P := by
      refine hu.trans (add_le_add (by linarith) ?_)
      exact mul_le_of_le_one_right (by positivity) hB₁
    calc
      _ = (1 + Q * B) ^ 2 * (p * (p + P * B)) := by dsimp [t]; ring
      _ ≤ (1 + A * B) * (p * (p + P * B)) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ _ := by
        dsimp only [C₁]
        nlinarith only [hu, mul_le_mul_of_nonneg_left hv (mul_nonneg hA hB)]
  have hi : (δ / 4)⁻¹ = 4 * δ⁻¹ := by field_simp
  have hdi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ₁
  have he : t * (P * (δ / 4)⁻¹ * B ^ 2) + (1 + (δ / 4)⁻¹) * (Q * B) ^ 2 ≤
      C₂ * δ⁻¹ * B ^ 2 := by
    rw [hi]
    have h₁ := mul_le_mul_of_nonneg_right ht' (show 0 ≤ P * (4 * δ⁻¹) * B ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right
      (show 1 + 4 * δ⁻¹ ≤ 5 * δ⁻¹ by linarith) (sq_nonneg (Q * B))
    dsimp only [C₂]
    nlinarith only [h₁, h₂]
  calc
    Z ≤ t * X + (1 + (δ / 4)⁻¹) * (Q * B) ^ 2 := hZ
    _ ≤ t * ((p + P * B) * Y + P * (δ / 4)⁻¹ * B ^ 2) +
        (1 + (δ / 4)⁻¹) * (Q * B) ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left hX ht) _
    _ ≤ (1 + δ + C₁ * B) * Y + C₂ * δ⁻¹ * B ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hc hY, he]
    _ ≤ _ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (by
          linarith only [mul_nonneg hC₂ hB]) hY)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (by positivity)) (sq_nonneg _))

/-- Absorb the cube-root factor and the inverse-gauge value term into the
common squared majorant for the weighted family. -/
theorem perturb_large_arithmetic {A F : ℝ} (hA : 0 ≤ A) (_hF : 0 ≤ F) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s E B J L G V : ℝ}, 0 < s → s ≤ 1 → 0 ≤ E → 0 ≤ B → 0 ≤ J →
      0 ≤ L → 0 ≤ G → 0 ≤ V → L ≤ 4 * (1 + J) → G ≤ 81 * B →
      G * L ≤ A * s⁻¹ * (1 + E) ^ 2 * B → V ≤ F * B →
      (1 + G * L) ^ (1 / 3 : ℝ) * (J + L * V ^ 2) + G ^ 2 + (G * L) ^ 2 ≤
        C * (s⁻¹ ^ 2 * (1 + E + B) ^ 4) * (J + B ^ 2) := by
  let C₁ := 1 + A
  let C₂ := 1 + 4 * F ^ 2
  refine ⟨C₁ * C₂ + 81 ^ 2 + A ^ 2, by dsimp [C₁, C₂]; positivity, ?_⟩
  intro s E B J L G V hs hs' hE hB hJ hL hG hV hL' hG' hA' hF'
  let R := 1 + E + B
  let S := s⁻¹
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hS : 1 ≤ S := (one_le_inv₀ hs).2 hs'
  have hC₁ : 1 ≤ C₁ := by dsimp [C₁]; linarith
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hR₂ : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hR₄ : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hR_B : B ≤ R := by dsimp [R]; linarith
  have hR_E : 1 + E ≤ R := by dsimp [R]; linarith
  have hS₂ : S ≤ S ^ 2 := le_self_pow₀ hS (by decide)
  have hA'' : G * L ≤ A * S * R ^ 3 := by
    refine hA'.trans ?_
    have h := mul_le_mul (pow_le_pow_left₀ (by positivity) hR_E 2) hR_B hB (sq_nonneg R)
    rw [show R ^ 3 = R ^ 2 * R by ring, mul_assoc (A * S)]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg hA hS₀)
  have hP : (1 + G * L) ^ (1 / 3 : ℝ) ≤ C₁ * S * R := by
    have hbase : 1 + G * L ≤ (C₁ * S * R) ^ 3 := by
      have h := one_le_mul_of_one_le_of_one_le hS (one_le_pow₀ (n := 3) hR)
      have htwo : 1 + G * L ≤ C₁ * S * R ^ 3 := by
        dsimp only [C₁]
        linarith only [hA'', h, show (1 + A) * S * R ^ 3 =
          S * R ^ 3 + A * S * R ^ 3 by ring]
      refine htwo.trans ?_
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (le_self_pow₀ hC₁ (by decide)) (le_self_pow₀ hS (by decide)) hS₀ (by positivity))
        (by positivity)
    refine (Real.rpow_le_rpow (by positivity) hbase (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hterm : J + L * V ^ 2 ≤ C₂ * (R ^ 2 * (J + B ^ 2)) := by
    have h₁ := mul_le_mul hL' (pow_le_pow_left₀ hV hF' 2) (sq_nonneg V) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hB hR_B 2) (mul_nonneg (show 0 ≤ 4 * F ^ 2 by positivity) hJ)
    have h₃ := mul_le_mul_of_nonneg_right hR₂ hJ
    have h₄ := mul_le_mul_of_nonneg_right hR₂ (show 0 ≤ 4 * F ^ 2 * B ^ 2 by positivity)
    dsimp only [C₂]
    nlinarith only [h₁, h₂, h₃, h₄, mul_nonneg (show 0 ≤ 4 * F ^ 2 by positivity)
      (mul_nonneg (sq_nonneg R) hJ), mul_nonneg (sq_nonneg R) (sq_nonneg B)]
  have hfast : S * R ^ 3 ≤ S ^ 2 * R ^ 4 :=
    mul_le_mul hS₂ (pow_le_pow_right₀ hR (by decide)) (by positivity) (sq_nonneg _)
  have hfirst : (1 + G * L) ^ (1 / 3 : ℝ) * (J + L * V ^ 2) ≤
      (C₁ * C₂) * (S ^ 2 * R ^ 4) * (J + B ^ 2) := by
    refine (mul_le_mul hP hterm (by positivity) (by positivity)).trans ?_
    calc
      _ = (C₁ * C₂) * (S * R ^ 3) * (J + B ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfast (by positivity)) (by positivity)
  have hAB : G * L ≤ A * S * R ^ 2 * B := by
    refine hA'.trans (mul_le_mul_of_nonneg_right ?_ hB)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR_E 2) (by positivity)
  have hsecond := pow_le_pow_left₀ hG hG' 2
  have hthird := pow_le_pow_left₀ (mul_nonneg hG hL) hAB 2
  have hB₂ : B ^ 2 ≤ J + B ^ 2 := by linarith
  have hbase : 1 ≤ S ^ 2 * R ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS) hR₄
  have hsecond' : G ^ 2 ≤ 81 ^ 2 * (S ^ 2 * R ^ 4) * (J + B ^ 2) := by
    refine hsecond.trans ?_
    nlinarith only [mul_le_mul hbase hB₂ (sq_nonneg B) (by positivity : 0 ≤ S ^ 2 * R ^ 4)]
  have hthird' : (G * L) ^ 2 ≤ A ^ 2 * (S ^ 2 * R ^ 4) * (J + B ^ 2) := by
    refine hthird.trans ?_
    rw [show (A * S * R ^ 2 * B) ^ 2 = A ^ 2 * (S ^ 2 * R ^ 4) * B ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hB₂ (by positivity)
  change _ ≤ (C₁ * C₂ + 81 ^ 2 + A ^ 2) * (S ^ 2 * R ^ 4) * _
  linarith only [hfirst, hsecond', hthird']

end AnomalousScaling
