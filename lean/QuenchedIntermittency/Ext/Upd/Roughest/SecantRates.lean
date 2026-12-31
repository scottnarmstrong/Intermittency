module

public import QuenchedIntermittency.Ext.Upd.Roughest.CellRates
import QuenchedIntermittency.Common.Rates.LogRate

/-! # The secant bound from two cell moment limits

This is the pathwise inequality in `sections/11-large.tex:22–26`.
-/

public section

open Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency

/-- A finite order-`t` limit and an order-`P` upper rate force the
corresponding lower secant bound on the growth rate of the maximum. -/
theorem qirough_exponent_le_secant {d : ℕ} [NeZero d] (ξ : Vec d) (hξ : vecNorm ξ = 1)
    (ω : ℤ → ShellField d) {t P ξt ξP : ℝ} (ht : 0 < t) (htP : t < P)
    (htlim : Tendsto (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
      (inviscidSpatialAvg t 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (ξt : EReal)))
    (hPlim : (ξP : EReal) ≤ upperLogRate (fun k ↦ ENNReal.ofReal
      (inviscidSpatialAvg P 0 (-((k : ℤ) + 2)) (by omega) ξ ω))) :
    roughestExponent ξ hξ ω ≤ ((1 - (ξP - ξt) / (P - t) : ℝ) : EReal) := by
  let B (k : ℕ) := (3 : ℝ) ^ ((k : ℤ) + 2) * roughestCell ((k : ℤ) + 2) (by omega) ξ hξ ω
  let X (p : ℝ) (k : ℕ) := ENNReal.ofReal
    (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)
  let c (k : ℕ) := (((k : ℝ) + 2) * Real.log 3)⁻¹
  let f (p : ℝ) (k : ℕ) := ENNReal.log (X p k) * (c k : EReal)
  let g (k : ℕ) := ENNReal.log (ENNReal.ofReal (B k)) * (c k : EReal)
  let ρ := 1 - roughestExponent ξ hξ ω
  let δ : ℝ := P - t
  have hδ : 0 < δ := sub_pos.2 htP
  have hl : ∀ k, f P k ≤ (((δ : EReal) * g ·) + f t) k := by
    intro k
    have hb : 0 ≤ B k := (qirough_cell_moment_bounds k ht.le ξ hξ ω).1
    have h := qirough_cell_moment_secant k ht htP.le ξ hξ ω
    have hmono := Common.qicommon_logRate_mono (ENNReal.ofReal_le_ofReal h) k
    change f P k ≤ ENNReal.log (ENNReal.ofReal
      (B k ^ δ * inviscidSpatialAvg t 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) * (c k : EReal) at hmono
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hb _),
      ← ENNReal.ofReal_rpow_of_nonneg hb hδ.le, ENNReal.log_mul_add, ENNReal.log_rpow,
      EReal.right_distrib_of_nonneg_of_ne_top (Common.qicommon_logRate_coeff_nonneg k)
        (EReal.coe_ne_top _), mul_assoc] at hmono
    exact hmono
  have htlim' : limsup (f t) atTop = (ξt : EReal) := htlim.limsup_eq
  have hmax : limsup (fun k ↦ (δ : EReal) * g k) atTop = (δ : EReal) * ρ := by
    rw [EReal.limsup_const_mul_of_nonneg_of_ne_top (by exact_mod_cast hδ.le) (EReal.coe_ne_top _)]
    congr 1
    exact qirough_maximum_rate ξ hξ ω
  have hr : (ξP : EReal) ≤ (δ : EReal) * ρ + (ξt : EReal) := by
    refine hPlim.trans ((limsup_le_limsup (Eventually.of_forall hl)).trans ?_)
    have hsum := EReal.limsup_add_le (u := fun k ↦ (δ : EReal) * g k) (v := f t) (f := atTop)
      (.inr (htlim'.trans_ne (EReal.coe_ne_top _))) (.inr (htlim'.trans_ne (EReal.coe_ne_bot _)))
    simpa only [hmax, htlim'] using hsum
  have hdiff := (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))).2 hr
  have hdiv := mul_le_mul_of_nonneg_left hdiff (show (0 : EReal) ≤ ((δ⁻¹ : ℝ) : EReal) by
    exact_mod_cast (inv_nonneg.mpr hδ.le))
  rw [← EReal.coe_sub, ← EReal.coe_mul, ← mul_assoc, ← EReal.coe_mul,
    inv_mul_cancel₀ hδ.ne', EReal.coe_one, one_mul, ← div_eq_inv_mul] at hdiv
  have h := EReal.sub_le_sub (le_refl ((1 : ℝ) : EReal)) hdiv
  change ((1 : ℝ) : EReal) - (1 - roughestExponent ξ hξ ω) ≤ _ at h
  rw [show (1 : EReal) - roughestExponent ξ hξ ω =
    ((1 : ℝ) : EReal) + -roughestExponent ξ hξ ω from rfl, EReal.sub_add_cancel_left,
    neg_neg, ← EReal.coe_sub] at h
  exact h

end QuenchedIntermittency
