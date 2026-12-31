module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the range

The ceiling bounds and moment estimates from Sections 3 and 7, and the threshold
principle from Appendix A.
-/

public section

namespace AnomalousScaling.Range

theorem block_length_bounds {κ γ : ℝ} {h : ℕ}
    (hh : (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉) :
    κ * |Real.logb 3 γ| ≤ (h : ℝ) ∧ (h : ℝ) ≤ κ * |Real.logb 3 γ| + 1 := by
  have hlo := Int.le_ceil (κ * |Real.logb 3 γ|)
  have hhi := (Int.ceil_lt_add_one (κ * |Real.logb 3 γ|)).le
  rw [← hh, Int.cast_natCast] at hlo hhi
  exact ⟨hlo, hhi⟩

private theorem abs_logb_three {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    |Real.logb 3 γ| = -Real.log γ / Real.log 3 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [Real.logb, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos hγ.le hγ1) h3.le), neg_div]

theorem four_le_block_length {κ γ : ℝ} {h : ℕ}
    (hγ : 0 < γ) (hγmax : γ ≤ 1 / 256) (hκ : 2 / 3 < κ)
    (hh : (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉) : 4 ≤ h := by
  have hinv : (243 : ℝ) ≤ γ⁻¹ := (le_inv_comm₀ (by norm_num) hγ).2
    (hγmax.trans (by norm_num))
  have hlog := Real.logb_le_logb_of_le (b := 3) (by norm_num) (by norm_num) hinv
  rw [Real.logb_inv, ← abs_of_nonpos (Real.logb_nonpos (by norm_num)
    hγ.le (hγmax.trans (by norm_num)))] at hlog
  have hfive : Real.logb 3 243 = 5 := by
    rw [show (243 : ℝ) = (3 : ℝ) ^ (5 : ℝ) by rw [Real.rpow_ofNat]; norm_num]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  rw [hfive] at hlog
  have hlt : (3 : ℝ) < h := by
    calc
      (3 : ℝ) < κ * 5 := by linarith only [hκ]
      _ ≤ κ * |Real.logb 3 γ| := mul_le_mul_of_nonneg_left hlog (by linarith only [hκ])
      _ ≤ h := (block_length_bounds hh).1
  exact (show 3 < h by exact_mod_cast hlt)

theorem three_rpow_neg_block_length_le {κ γ : ℝ} {h : ℕ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hh : (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉) :
    (3 : ℝ) ^ (-(h : ℝ)) ≤ γ ^ κ := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlo := (block_length_bounds hh).1
  rw [abs_logb_three hγ hγ1, ← mul_div_assoc, div_le_iff₀ h3] at hlo
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.rpow_def_of_pos hγ]
  exact Real.exp_le_exp.mpr (by linarith only [hlo])

theorem abs_log_le_inv_mul_block_length {κ γ : ℝ} {h : ℕ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hκ : 2 / 3 < κ)
    (hh : (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉) :
    |Real.log γ| ≤ κ⁻¹ * Real.log 3 * h ∧ κ⁻¹ * Real.log 3 * h ≤ 2 * h := by
  have hκpos : 0 < κ := by linarith only [hκ]
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlo := (block_length_bounds hh).1
  rw [abs_logb_three hγ hγ1, ← mul_div_assoc, div_le_iff₀ h3] at hlo
  constructor
  · rw [abs_of_nonpos (Real.log_nonpos hγ.le hγ1), inv_mul_eq_div, div_mul_eq_mul_div,
      le_div_iff₀ hκpos]
    linarith only [hlo]
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg h)
    rw [inv_mul_eq_div, div_le_iff₀ hκpos]
    linarith only [hκ, Real.log_three_lt_d9]

theorem one_lt_two_mul_kappa_mul_one_sub {κ γ : ℝ}
    (hγmax : γ ≤ 1 / 256) (hκ : 2 / 3 < κ) :
    1 < 2 * κ * (1 - γ) := by
  calc
    (1 : ℝ) < 2 * κ * (1 - 1 / 256) := by linarith only [hκ]
    _ ≤ 2 * κ * (1 - γ) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hγmax 1) (by linarith only [hκ])

theorem exp_mul_block_length_le {κ γ : ℝ} {h : ℕ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hh : (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉) {E : ℝ} (hE : 0 ≤ E) :
    Real.exp (E * h) ≤ Real.exp E * γ ^ (-E * κ / Real.log 3) := by
  have hhi := mul_le_mul_of_nonneg_left (block_length_bounds hh).2 hE
  rw [abs_logb_three hγ hγ1] at hhi
  rw [Real.rpow_def_of_pos hγ, ← Real.exp_add, Real.exp_le_exp]
  convert hhi using 1
  ring

theorem two_mul_add_le_mul_add_two {p d : ℝ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    2 * (p + d) ≤ p * (d + 2) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ d by linarith only [hd])]

theorem growth_exponent_bounds {p d : ℝ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    p ^ 2 / (2 * (d + 2)) ≤ p * (p + d) / (2 * (d + 2)) ∧
    p * (p + d) / (2 * (d + 2)) ≤ p ^ 2 / 4 ∧
    p ≤ 2 * (p * (p + d) / (2 * (d + 2))) := by
  have hd0 : 0 ≤ d := by linarith only [hd]
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hden : 0 < 2 * (d + 2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ hden.le
    nlinarith only [mul_nonneg hp0 hd0]
  · rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    nlinarith only [mul_le_mul_of_nonneg_left (two_mul_add_le_mul_add_two hp hd) hp0]
  · rw [← mul_div_assoc, le_div_iff₀ hden]
    nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hp)]

theorem mul_sqrt_le_range {p γ c : ℝ} {h : ℕ} (hγ : 0 ≤ γ) (hh : 0 < h) (hc : 0 ≤ c)
    (hrange : p ^ 2 * γ * h ≤ c ^ 2) :
    p * Real.sqrt γ ≤ c * (h : ℝ) ^ (-1 / 2 : ℝ) := by
  have hh' : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hh'.le, ← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hh')]
  apply le_of_sq_le_sq _ hc
  rwa [mul_pow, mul_pow, Real.sq_sqrt hγ, Real.sq_sqrt hh'.le]

theorem mul_gamma_block_length_pow_five_le_range {p γ c : ℝ} {h : ℕ}
    (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hrange : p ^ 2 * γ * h ≤ c ^ 2) :
    p * γ * (h : ℝ) ^ 5 ≤ c * Real.sqrt (γ * (h : ℝ) ^ 9) := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (Real.sqrt_nonneg _))
  rw [mul_pow c, Real.sq_sqrt (by positivity)]
  convert mul_le_mul_of_nonneg_right hrange (show 0 ≤ γ * (h : ℝ) ^ 9 by positivity) using 1
  ring

theorem range_pow_bounds {p γ c : ℝ} {h : ℕ}
    (hp : 0 ≤ p) (hγ : 0 ≤ γ) (hh : 0 < h) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hrange : p ^ 2 * γ * h ≤ c ^ 2) (hsmall : γ * (h : ℝ) ^ 9 ≤ 1) :
    p * γ * (h : ℝ) ^ 4 ≤ p * Real.sqrt γ ∧ p ^ 3 * γ ^ 2 * (h : ℝ) ^ 5 ≤ p ^ 2 * γ := by
  have hh1 : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hpow : (h : ℝ) ^ 8 ≤ (h : ℝ) ^ 9 := pow_le_pow_right₀ hh1 (by decide)
  have hsmall' := (mul_le_mul_of_nonneg_left hpow hγ).trans hsmall
  have hfour : γ * (h : ℝ) ^ 4 ≤ Real.sqrt γ := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hγ]
    convert mul_le_mul_of_nonneg_left hsmall' hγ using 1 <;> ring
  have hfive := (mul_gamma_block_length_pow_five_le_range hγ hc hrange).trans
    (mul_le_mul hc1 (Real.sqrt_le_one.mpr hsmall) (Real.sqrt_nonneg _) zero_le_one)
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hfour hp
  · calc
      _ = (p ^ 2 * γ) * (p * γ * (h : ℝ) ^ 5) := by ring
      _ ≤ (p ^ 2 * γ) * (1 * 1) := mul_le_mul_of_nonneg_left hfive (by positivity)
      _ = _ := by ring

theorem mul_gamma_le_range {p γ c : ℝ} {h : ℕ}
    (hγ : 0 ≤ γ) (hh : 0 < h) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hrange : p ^ 2 * γ * h ≤ c ^ 2) :
    p * γ ≤ Real.sqrt γ * (h : ℝ) ^ (-1 / 2 : ℝ) := by
  have hc' : c * (h : ℝ) ^ (-1 / 2 : ℝ) ≤ (h : ℝ) ^ (-1 / 2 : ℝ) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (Nat.cast_nonneg h) (-1 / 2))
  have hsqrt := (mul_sqrt_le_range hγ hh hc hrange).trans hc'
  calc
    _ = (p * Real.sqrt γ) * Real.sqrt γ := by rw [mul_assoc, Real.mul_self_sqrt hγ]
    _ ≤ ((h : ℝ) ^ (-1 / 2 : ℝ)) * Real.sqrt γ :=
      mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

theorem root_range_bounds {p γ : ℝ} {h : ℕ} (hγ : 0 ≤ γ) (hh : 0 < h)
    (hpγ : p * γ ≤ Real.sqrt γ * (h : ℝ) ^ (-1 / 2 : ℝ)) :
    Real.sqrt (p * γ) ≤ γ ^ (1 / 4 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ) ∧
    γ * (h : ℝ) ^ 2 * (p + h) ≤ Real.sqrt γ * (h : ℝ) ^ (3 / 2 : ℝ) + γ * (h : ℝ) ^ 3 := by
  have hh' : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  constructor
  · calc
      _ ≤ Real.sqrt (Real.sqrt γ * (h : ℝ) ^ (-1 / 2 : ℝ)) := Real.sqrt_le_sqrt hpγ
      _ = _ := by
        rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow γ,
          Real.sqrt_eq_rpow (γ ^ (1 / 2 : ℝ)), Real.sqrt_eq_rpow ((h : ℝ) ^ (-1 / 2 : ℝ)),
          ← Real.rpow_mul hγ, ← Real.rpow_mul hh'.le]
        norm_num
  · have hhpow : (h : ℝ) ^ (-1 / 2 : ℝ) * (h : ℝ) ^ 2 = (h : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_add hh']
      norm_num
    calc
      _ = p * γ * (h : ℝ) ^ 2 + γ * (h : ℝ) ^ 3 := by ring
      _ ≤ (Real.sqrt γ * (h : ℝ) ^ (-1 / 2 : ℝ)) * (h : ℝ) ^ 2 + γ * (h : ℝ) ^ 3 :=
        add_le_add_left (mul_le_mul_of_nonneg_right hpγ (by positivity)) _
      _ = _ := by rw [mul_assoc (Real.sqrt γ), hhpow]

open Filter
open scoped Topology

private theorem eventually_block_length_threshold {κ : ℝ} (hκ : 2 / 3 < κ)
    (C : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) {c' : ℝ} (hc' : 0 < c') :
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ h : ℕ, (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉ →
      C ≤ (h : ℝ) ∧ γ ^ a * (h : ℝ) ^ b ≤ c' := by
  have hκ0 : 0 < κ := by linarith only [hκ]
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let B := κ / Real.log 3 + 1
  let β := max b 0
  have hB : 0 < B := by dsimp [B]; positivity
  have hBβ : 0 < B ^ β := Real.rpow_pos_of_pos hB _
  have hsmall := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero β (neg_neg_of_pos ha)).bound
    (div_pos hc' hBβ)
  let M := max 1 (C / (κ / Real.log 3))
  filter_upwards [hsmall, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 256),
    Ioc_mem_nhdsGT (Real.exp_pos (-M))] with γ hγsmall hγrange hγexp h hh
  have hγ : 0 < γ := hγrange.1
  have hγ1 : γ ≤ 1 := hγrange.2.trans (by norm_num)
  have hlog : M ≤ |Real.log γ| := by
    have hlog := Real.log_le_log hγ hγexp.2
    rw [Real.log_exp] at hlog
    rwa [abs_of_nonpos (Real.log_nonpos hγ.le hγ1), le_neg]
  have hlog1 : 1 ≤ |Real.log γ| := (le_max_left _ _).trans hlog
  have hbound := block_length_bounds hh
  rw [abs_logb_three hγ hγ1, ← abs_of_nonpos (Real.log_nonpos hγ.le hγ1)] at hbound
  have hh1 : 1 ≤ (h : ℝ) := by
    exact_mod_cast (show 1 ≤ h from le_trans (by decide : 1 ≤ 4)
      (four_le_block_length hγ hγrange.2 hκ hh))
  refine ⟨?_, ?_⟩
  · have hC : C / (κ / Real.log 3) ≤ |Real.log γ| := (le_max_right _ _).trans hlog
    rw [div_le_iff₀ (div_pos hκ0 h3)] at hC
    exact hC.trans (by convert hbound.1 using 1; ring)
  · have hhupper : (h : ℝ) ≤ B * |Real.log γ| := by
      calc
        _ ≤ κ * (|Real.log γ| / Real.log 3) + 1 := hbound.2
        _ ≤ κ * (|Real.log γ| / Real.log 3) + |Real.log γ| := add_le_add_right hlog1 _
        _ = _ := by dsimp [B]; ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hγ.le _), Real.rpow_neg hγ.le,
      ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hγ _)] at hγsmall
    calc
      _ ≤ γ ^ a * (h : ℝ) ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh1 (le_max_left _ _))
          (Real.rpow_nonneg hγ.le _)
      _ ≤ γ ^ a * (B * |Real.log γ|) ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhupper (le_max_right _ _))
          (Real.rpow_nonneg hγ.le _)
      _ = (|Real.log γ| ^ β * γ ^ a) * B ^ β := by
        rw [Real.mul_rpow hB.le (abs_nonneg _)]
        ring
      _ ≤ (c' / B ^ β) * B ^ β := mul_le_mul_of_nonneg_right hγsmall hBβ.le
      _ = c' := div_mul_cancel₀ _ hBβ.ne'

/-- The threshold can be chosen after the constants in one power and block-length condition. -/
theorem exists_block_length_threshold {κ : ℝ} (hκ : 2 / 3 < κ)
    (C : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) {c' : ℝ} (hc' : 0 < c') :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ h : ℕ, (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉ →
          C ≤ (h : ℝ) ∧ γ ^ a * (h : ℝ) ^ b ≤ c' := by
  obtain ⟨δ, hδ, hbound⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp
    (eventually_block_length_threshold hκ C ha b hc')
  refine ⟨min δ (1 / 256), lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  exact fun γ hγ hγδ ↦ hbound ⟨hγ, hγδ.trans (min_le_left _ _)⟩

end AnomalousScaling.Range
