module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LeftRight
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic summation and choice of the initial width

The summation converges when the increment exponent is positive. The initial
width balances the (L^2) term and the term from fractional control.
-/

public section

open Filter Set
open scoped Topology

namespace QuenchedIntermittency.FaceAverage

/-- A positive power in the dyadic increment bound gives a bound for the
right limit in terms of the value at any admissible initial width. -/
theorem qigrowD_dyadic_bound {D : ℝ → ℝ} {L a B r : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hlim : Tendsto D (𝓝[>] 0) (𝓝 L))
    (hstep : ∀ t, 0 < t → t ≤ r → |D (2 * t) - D t| ≤ B * t ^ a)
    {t : ℝ} (ht : 0 < t) (htr : t ≤ r) :
    |L| ≤ |D t| + B * t ^ a / (1 - (1 / 2 : ℝ) ^ a) := by
  let u (n : ℕ) := t * (1 / 2 : ℝ) ^ n
  let b := (1 / 2 : ℝ) ^ a
  let C := B * t ^ a / (1 - b)
  have hb₀ : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hb₁ : b < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hC : 0 ≤ C := div_nonneg (by positivity) (sub_nonneg.mpr hb₁.le)
  have hCid : C * (1 - b) = B * t ^ a := div_mul_cancel₀ _ (sub_pos.mpr hb₁).ne'
  have hu₀ (n : ℕ) : 0 < u n := by dsimp [u]; positivity
  have hur (n : ℕ) : u n ≤ r := by
    refine le_trans ?_ htr
    exact mul_le_of_le_one_right ht.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hu (n : ℕ) : 2 * u (n + 1) = u n := by dsimp [u]; rw [pow_succ]; ring
  have hup (n : ℕ) : (u n) ^ a = t ^ a * b ^ n := by
    dsimp [u, b]
    rw [Real.mul_rpow ht.le (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  have hsum (n : ℕ) : |D (u n)| ≤ |D t| + C * (1 - b ^ n) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have he := hstep (u (n + 1)) (hu₀ _) (hur _)
      rw [hu, abs_sub_comm, hup] at he
      calc
        _ ≤ |D (u n)| + |D (u (n + 1)) - D (u n)| := by
          simpa only [add_sub_cancel] using abs_add_le (D (u n)) (D (u (n + 1)) - D (u n))
        _ ≤ (|D t| + C * (1 - b ^ n)) + B * (t ^ a * b ^ (n + 1)) := add_le_add ih he
        _ ≤ _ := by
          rw [← mul_assoc B, ← hCid, pow_succ]
          have hn : 0 ≤ C * (1 - b) * b ^ n := by positivity
          have hsmall := mul_le_of_le_one_right hn hb₁.le
          nlinarith only [hsmall]
  have htend : Tendsto u atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul t, .of_forall hu₀⟩
  refine le_of_tendsto (hlim.comp htend).abs (.of_forall fun n ↦ (hsum n).trans ?_)
  exact add_le_add le_rfl (mul_le_of_le_one_right hC (sub_le_self 1 (pow_nonneg hb₀.le n)))

/-- Balance the two width-dependent terms when the (L^2) size is positive.
The width is (r (A/(A+H))^{1/s}), so it always lies in the permitted interval. -/
theorem qigrowD_optimize_width {s r b c : ℝ} (hs : 1 / 2 < s) (hr : 0 < r)
    (hb : 0 < b) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A H L : ℝ}, 0 < A → 0 ≤ H →
      (∀ t, 0 < t → t ≤ r → L ≤ b * t ^ (-(1 / 2 : ℝ)) * A + c * t ^ (s - 1 / 2) * H) →
      L ≤ C * A ^ (1 - 1 / (2 * s)) * (H + A) ^ (1 / (2 * s)) := by
  let α : ℝ := 1 / (2 * s)
  refine ⟨(b + c * r ^ s) * r ^ (-(1 / 2 : ℝ)), by positivity, ?_⟩
  intro A H L hA hH h
  let P := H + A
  have hP : 0 < P := add_pos_of_nonneg_of_pos hH hA
  have hs₀ : 0 < s := by linarith only [hs]
  let u := A / P
  have hu₀ : 0 < u := div_pos hA hP
  have hu₁ : u ≤ 1 := (div_le_one hP).2 (le_add_of_nonneg_left hH)
  let t := r * u ^ (1 / s)
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : t ≤ r := mul_le_of_le_one_right hr.le (Real.rpow_le_one hu₀.le hu₁ (by positivity))
  have hts : t ^ s = r ^ s * u := by
    dsimp only [t]
    rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_mul hu₀.le, one_div,
      inv_mul_cancel₀ hs₀.ne', Real.rpow_one]
  have htA : t ^ (-(1 / 2 : ℝ)) * A =
      r ^ (-(1 / 2 : ℝ)) * (A ^ (1 - α) * P ^ α) := by
    dsimp only [t]
    rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_mul hu₀.le,
      show 1 / s * -(1 / 2 : ℝ) = -α by dsimp [α]; ring]
    dsimp only [u]
    rw [Real.div_rpow hA.le hP.le, Real.rpow_neg hP.le, div_inv_eq_mul]
    rw [show r ^ (-(1 / 2 : ℝ)) * (A ^ (-α) * P ^ α) * A =
      r ^ (-(1 / 2 : ℝ)) * ((A * A ^ (-α)) * P ^ α) by ring]
    conv_lhs => arg 2; arg 1; arg 1; rw [← Real.rpow_one A]
    rw [← Real.rpow_add hA]
    simp only [sub_eq_add_neg]
  have htail : t ^ (s - 1 / 2) * H ≤ r ^ s * (t ^ (-(1 / 2 : ℝ)) * A) := by
    calc
      _ ≤ t ^ (s - 1 / 2) * P :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA.le) (Real.rpow_nonneg ht.le _)
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add ht, hts]
        dsimp only [u]
        field_simp
  calc
    L ≤ b * t ^ (-(1 / 2 : ℝ)) * A + c * t ^ (s - 1 / 2) * H := h t ht htr
    _ ≤ (b + c * r ^ s) * (t ^ (-(1 / 2 : ℝ)) * A) := by
      have hh := mul_le_mul_of_nonneg_left htail hc
      linarith only [hh, show c * (t ^ (s - 1 / 2) * H) = c * t ^ (s - 1 / 2) * H by ring,
        show (b + c * r ^ s) * (t ^ (-(1 / 2 : ℝ)) * A) =
          b * t ^ (-(1 / 2 : ℝ)) * A + c * (r ^ s * (t ^ (-(1 / 2 : ℝ)) * A)) by ring]
    _ = _ := by rw [htA]; ring

end QuenchedIntermittency.FaceAverage
