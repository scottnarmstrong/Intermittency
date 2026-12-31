module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The constant in the window lower bound -/

public section

namespace QuenchedIntermittency.Window

/-- The good-event bounds and the scale comparison give the lower bound at the full window scale. The loss of the
mean is `lam`, the one of the maximal sum is `G`, the one of the scale comparison is `J ^ p`, and `b`, `r`
bound the roots of order `p`. -/
theorem qiwinlowB_finish_readout_of_jump {p ρ r b J lam G E Z F A Y S T : ℝ} (hp : 0 < p)
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hb : 0 ≤ b) (hJ : 0 < J) (hlam : 0 ≤ lam) (hG : 0 ≤ G) (hE : 0 ≤ E)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hrρ : r ≤ ρ ^ (1 / p)) (hroot : 2 * b ≤ (lam / 4) ^ (1 / p)) (hsmall : E * G ^ (1 / p) ≤ b)
    (hZ : lam * T / 4 ≤ Z) (hmax : F ≤ G * T)
    (hcmp : Z ^ (1 / p) ≤ A ^ (1 / p) + E * F ^ (1 / p))
    (hgeom : ρ * A ≤ Y) (hscale : S ≤ J ^ p * T) :
    (r * b * J⁻¹) ^ p * S ≤ Y := by
  have hinv : 0 ≤ 1 / p := by positivity
  have hlow : 2 * b * T ^ (1 / p) ≤ Z ^ (1 / p) := by
    have H := Real.rpow_le_rpow (by positivity) hZ hinv
    rw [mul_div_right_comm, Real.mul_rpow (by positivity) hT] at H
    exact (mul_le_mul_of_nonneg_right hroot (by positivity)).trans H
  have hu : E * F ^ (1 / p) ≤ b * T ^ (1 / p) := by
    have H := Real.rpow_le_rpow hF hmax hinv
    rw [Real.mul_rpow hG hT] at H
    refine (mul_le_mul_of_nonneg_left H hE).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (by positivity)
  have hYroot : r * (b * T ^ (1 / p)) ≤ Y ^ (1 / p) := by
    have H := Real.rpow_le_rpow (mul_nonneg hρ hA) hgeom hinv
    rw [Real.mul_rpow hρ hA] at H
    exact (mul_le_mul hrρ (by linarith only [hlow, hcmp, hu]) (by positivity) (by positivity)).trans H
  have hSr := Real.rpow_le_rpow hS hscale hinv
  rw [Real.mul_rpow (by positivity) hT, ← Real.rpow_mul hJ.le, mul_one_div_cancel hp.ne',
    Real.rpow_one] at hSr
  have hR := (mul_le_mul_of_nonneg_left hSr (show 0 ≤ r * b * J⁻¹ by positivity)).trans
    (le_of_eq (show _ = r * (b * T ^ (1 / p)) * (J⁻¹ * J) by ring))
  rw [inv_mul_cancel₀ hJ.ne', mul_one] at hR
  have hfinal := Real.rpow_le_rpow (by positivity) (hR.trans hYroot) hp.le
  have hundo {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / p)) ^ p = x := by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one]
  rwa [Real.mul_rpow (by positivity) (by positivity), hundo hS, hundo ((mul_nonneg hρ hA).trans hgeom)] at hfinal

/-- The good-event bounds and the scale comparison give the lower bound at the full window scale. The loss of the
mean is `lam`, the one of the maximal sum is `G`, and `b`, `r` bound the roots of order `p`. -/
theorem qiwinlowB_finish_readout_of_roots {p ρ r b lam G E Z F A Y S T : ℝ} (hp : 0 < p)
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hb : 0 ≤ b) (hlam : 0 ≤ lam) (hG : 0 ≤ G) (hE : 0 ≤ E)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hrρ : r ≤ ρ ^ (1 / p)) (hroot : 2 * b ≤ (lam / 4) ^ (1 / p)) (hsmall : E * G ^ (1 / p) ≤ b)
    (hZ : lam * T / 4 ≤ Z) (hmax : F ≤ G * T)
    (hcmp : Z ^ (1 / p) ≤ A ^ (1 / p) + E * F ^ (1 / p))
    (hgeom : ρ * A ≤ Y) (hscale : S ≤ Real.exp (p / 2) * T) :
    (r * b * Real.exp (-(1 / 2))) ^ p * S ≤ Y := by
  rw [Real.exp_neg]
  refine qiwinlowB_finish_readout_of_jump hp hρ hr hb (Real.exp_pos _) hlam hG hE hA hF hS hT hrρ hroot
    hsmall hZ hmax hcmp hgeom ?_
  rwa [← Real.exp_mul, one_div_mul_eq_div]

/-- The three root bounds at the orders at least two, with `b = (4 √d)⁻¹` and `r = √ρ`. -/
theorem qiwinlowB_quadratic_roots {d p ρ C₄ E η : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC₄ : 1 ≤ C₄) (hE : 0 ≤ E) (hη : 0 < η) (hη1 : η ≤ 1)
    (hsmall : E * Real.sqrt (d / η) * C₄ ≤ (4 * Real.sqrt d)⁻¹) :
    Real.sqrt ρ ≤ ρ ^ (1 / p) ∧ 2 * (4 * Real.sqrt d)⁻¹ ≤ (d ^ (-p / 2) / 4) ^ (1 / p) ∧
      E * ((d / η) * C₄ ^ p) ^ (1 / p) ≤ (4 * Real.sqrt d)⁻¹ ∧
      2 * (Real.sqrt ρ / (8 * Real.sqrt d * Real.exp (1 / 2))) =
        Real.sqrt ρ * (4 * Real.sqrt d)⁻¹ * Real.exp (-(1 / 2)) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hinv2 : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp
  have hds : 0 < Real.sqrt d := Real.sqrt_pos.2 (zero_lt_one.trans_le hd)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hinv2
  · rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity : 0 ≤ d),
      show -p / 2 * (1 / p) = - (1 / 2) by field_simp, Real.rpow_neg (by positivity : 0 ≤ d),
      ← Real.sqrt_eq_rpow]
    have hquarter : (1 / 2 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ (1 / p) := by
      have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (4 : ℝ)⁻¹)
        (by norm_num) hinv2
      simpa only [← Real.sqrt_eq_rpow, show (4 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using this
    calc
      _ = (Real.sqrt d)⁻¹ * (1 / 2) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hquarter (by positivity)
  · have hk : 1 ≤ d / η := (le_div_iff₀ hη).2 (by simpa only [one_mul] using hη1.trans hd)
    have hroot := Real.rpow_le_rpow_of_exponent_le hk hinv2
    rw [← Real.sqrt_eq_rpow] at hroot
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity : 0 ≤ C₄),
      mul_one_div_cancel hp0.ne', Real.rpow_one, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hE) (by positivity)).trans hsmall
  · rw [Real.exp_neg]
    field_simp
    ring

/-- The good-event bounds and the scale comparison give the lower bound at the
full window scale, in the moment form used by the slope-net argument. -/
theorem qiwinlowB_finish_readout {d p ρ C₄ E η Z F A Y S T : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC₄ : 1 ≤ C₄) (hE : 0 ≤ E)
    (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 ≤ A) (hF : 0 ≤ F) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hZ : d ^ (-p / 2) * T / 4 ≤ Z) (hmax : F ≤ (d / η) * C₄ ^ p * T)
    (hsmall : E * Real.sqrt (d / η) * C₄ ≤ (4 * Real.sqrt d)⁻¹)
    (hcmp : Z ^ (1 / p) ≤ A ^ (1 / p) + E * F ^ (1 / p))
    (hgeom : ρ * A ≤ Y) (hscale : S ≤ Real.exp (p / 2) * T) :
    (2 * (Real.sqrt ρ / (8 * Real.sqrt d * Real.exp (1 / 2)))) ^ p * S ≤ Y := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := qiwinlowB_quadratic_roots hd hp hρ hρ1 hC₄ hE hη hη1 hsmall
  rw [h₄]
  exact qiwinlowB_finish_readout_of_roots (zero_lt_two.trans_le hp) hρ.le (by positivity) (by positivity)
    (by positivity) (by positivity) hE hA hF hS hT h₁ h₂ h₃ hZ hmax hcmp hgeom hscale

end QuenchedIntermittency.Window
