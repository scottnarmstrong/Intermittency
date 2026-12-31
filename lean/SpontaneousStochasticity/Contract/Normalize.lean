module

public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith

/-! # Normalizing the sensitivity estimates

The scalar estimates in sections/05-contraction.tex:370–378 control both
coefficients after division by the diffusivity of the restored field.
-/

public section

namespace SpontaneousStochasticity.Contract

open scoped ENNReal

/-- Combine the omission and reinsertion estimates and normalize by the
restored diffusivity. The two errors in the pairing may be extended nonnegative
bounds. -/
theorem contraction_normalizeSensitivity
    {s top neutral comparison gain slope truncation omission reinsertion theta x y a b : ℝ}
    {rho : ENNReal}
    (hs : 0 < s) (htop : 0 < top) (hle : s ≤ comparison)
    (hgain : 0 ≤ gain) (hslope : 0 < s * slope)
    (hslopeGain : s * slope ≤ (1 - gain) * comparison)
    (hOmit : |neutral - comparison| ≤ omission * s)
    (hRestore : |top - neutral| ≤ reinsertion * s)
    (hOmitSmall : omission ≤ gain / 16) (hRestoreSmall : reinsertion ≤ gain / 16)
    (htrunc : 0 ≤ truncation) (htruncSmall : (5 / 3) * truncation ≤ gain / 4)
    (hratio : s ≤ (5 / 3) * top) (htheta : 0 ≤ theta)
    (ha : a ≤ gain / 2) (hb : (5 / 3) * (omission + reinsertion) ≤ b)
    (hPair : ENNReal.ofReal |y| ≤
      ENNReal.ofReal (s * (slope + truncation) * theta) +
        ENNReal.ofReal (s * omission) * rho)
    (hPairRestore : ENNReal.ofReal |x - y| ≤ ENNReal.ofReal (s * reinsertion) * rho) :
    ENNReal.ofReal (|x| / top) ≤
      ENNReal.ofReal (1 - a) * ENNReal.ofReal theta + ENNReal.ofReal b * rho := by
  have hc : 0 < comparison := hs.trans_le hle
  have hg1 : gain < 1 := by
    have h := (mul_pos_iff_of_pos_right hc).mp (hslope.trans_le hslopeGain)
    linarith only [h]
  have hOmit0 : 0 ≤ omission :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hOmit) hs
  have hRestore0 : 0 ≤ reinsertion :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hRestore) hs
  have hclose : comparison - top ≤ gain / 8 * comparison := by
    have h₁ := (abs_le.mp hOmit).1
    have h₂ := (abs_le.mp hRestore).1
    have hsum : omission + reinsertion ≤ gain / 8 := by
      linarith only [hOmitSmall, hRestoreSmall]
    have hsum' := (mul_le_mul_of_nonneg_right hsum hs.le).trans
      (mul_le_mul_of_nonneg_left hle (show 0 ≤ gain / 8 by positivity))
    linarith only [h₁, h₂, hsum']
  have hden : 0 < 1 - gain / 8 := by linarith only [hg1]
  have htopLower : (1 - gain / 8) * comparison ≤ top := by
    linarith only [hclose]
  have hfrac : (1 - gain) / (1 - gain / 8) ≤ 1 - 3 / 4 * gain := by
    apply (div_le_iff₀ hden).2
    nlinarith only [hgain, sq_nonneg gain]
  have hslope' : s * slope / top ≤ (1 - gain) / (1 - gain / 8) := by
    apply (div_le_iff₀ htop).2
    have hq : 0 ≤ (1 - gain) / (1 - gain / 8) :=
      div_nonneg (by linarith only [hg1]) hden.le
    calc
      _ ≤ (1 - gain) * comparison := hslopeGain
      _ = ((1 - gain) / (1 - gain / 8)) * ((1 - gain / 8) * comparison) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left htopLower hq
  have htrunc' : s * truncation / top ≤ gain / 4 :=
    ((div_le_iff₀ htop).2 (by
      calc
        s * truncation ≤ ((5 / 3) * top) * truncation :=
          mul_le_mul_of_nonneg_right hratio htrunc
        _ = ((5 / 3) * truncation) * top := by ring)).trans htruncSmall
  have hcoef : s * (slope + truncation) / top ≤ 1 - a := by
    rw [mul_add, add_div]
    linarith only [hslope'.trans hfrac, htrunc', ha]
  have hb' : (s * omission + s * reinsertion) / top ≤ b := by
    apply (div_le_iff₀ htop).2
    rw [← mul_add]
    calc
      _ ≤ ((5 / 3) * top) * (omission + reinsertion) :=
        mul_le_mul_of_nonneg_right hratio (add_nonneg hOmit0 hRestore0)
      _ = ((5 / 3) * (omission + reinsertion)) * top := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb htop.le
  have hAbs : |x| ≤ |x - y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x - y) y
  have hnum : ENNReal.ofReal |x| ≤ ENNReal.ofReal (s * (slope + truncation) * theta) +
      ENNReal.ofReal (s * omission + s * reinsertion) * rho := by
    calc
      _ ≤ ENNReal.ofReal |x - y| + ENNReal.ofReal |y| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hAbs
      _ ≤ _ := by
        rw [ENNReal.ofReal_add (mul_nonneg hs.le hOmit0) (mul_nonneg hs.le hRestore0), add_mul]
        rw [add_comm (ENNReal.ofReal |x - y|), ← add_assoc]
        exact add_le_add hPair hPairRestore
  calc
    _ = ENNReal.ofReal top⁻¹ * ENNReal.ofReal |x| := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr htop.le), div_eq_mul_inv, mul_comm]
    _ ≤ _ := by
      apply (mul_le_mul' le_rfl hnum).trans
      rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr htop.le),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr htop.le)]
      rw [show top⁻¹ * (s * (slope + truncation) * theta) =
        (s * (slope + truncation) / top) * theta by ring,
        show top⁻¹ * (s * omission + s * reinsertion) =
          (s * omission + s * reinsertion) / top by ring]
      exact add_le_add ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoef htheta)).trans_eq
        (ENNReal.ofReal_mul (by linarith only [ha, hg1]))) (mul_le_mul' (ENNReal.ofReal_le_ofReal hb') le_rfl)

end SpontaneousStochasticity.Contract
