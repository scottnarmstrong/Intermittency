module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Logarithmic growth rates

The extended logarithm handles zero samples, and polynomial factors do not
affect the limiting exponential rate.
Adapted from `AnomalousScaling/Proof/Main/AlmostSure.lean`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace AZCondensed.AsUpper

/-- Characterize a logarithmic upper rate by eventual exponential bounds. -/
theorem asUpper_limsup_le_iff_exp (X : ℤ → ℝ≥0∞) (n : ℤ) {L a : ℝ} (hL : 0 < L) :
    limsup (fun m : ℤ ↦ ENNReal.log (X m) / (L * ((m : ℝ) - n) : ℝ)) atTop ≤ (a : EReal) ↔
      ∀ t : ℝ, a < t → ∀ᶠ m : ℤ in atTop,
        X m ≤ ENNReal.ofReal (Real.exp (L * t * ((m : ℝ) - n))) := by
  have H (m : ℤ) (hm : n + 1 ≤ m) (t : ℝ) :
      ENNReal.log (X m) / (L * ((m : ℝ) - n) : ℝ) ≤ (t : EReal) ↔
        X m ≤ ENNReal.ofReal (Real.exp (L * t * ((m : ℝ) - n))) := by
    have hD : 0 < L * ((m : ℝ) - n) :=
      mul_pos hL (sub_pos.mpr (by exact_mod_cast (show n < m by omega)))
    rw [EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hD) (EReal.coe_ne_top _),
      ← EReal.coe_mul, ← ENNReal.log_le_log_iff,
      ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
      show L * ((m : ℝ) - n) * t = L * t * ((m : ℝ) - n) by ring]
  constructor
  · intro h t ht
    filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt (EReal.coe_lt_coe_iff.mpr ht)),
      eventually_ge_atTop (n + 1)] with m hmt hm
    exact (H m hm t).mp hmt.le
  · intro h
    by_contra! h'
    obtain ⟨t, ht, htr⟩ := EReal.exists_rat_btwn_of_lt h'
    apply htr.not_ge
    refine limsup_le_of_le (h := ?_)
    filter_upwards [h t (EReal.coe_lt_coe_iff.mp ht), eventually_ge_atTop (n + 1)] with m hm hmn
    exact (H m hmn t).mpr hm

/-- A fixed power of the scale separation is eventually dominated by any
positive exponential rate. -/
private theorem asUpper_eventually_poly_le_exp (n : ℤ) (K b : ℝ) (hb : 0 < b) (k : ℕ) :
    ∀ᶠ m : ℤ in atTop, K * ((m : ℝ) - n) ^ k ≤ Real.exp (b * ((m : ℝ) - n)) := by
  have hdepth : Tendsto (fun m : ℤ ↦ (m : ℝ) - n) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(n : ℝ)) tendsto_intCast_atTop_atTop
  have ht := (tendsto_exp_mul_div_rpow_atTop (k : ℝ) b hb).comp hdepth
  filter_upwards [ht.eventually_ge_atTop K, eventually_ge_atTop (n + 1)] with m hm hn
  have hpos : 0 < (m : ℝ) - n := sub_pos.mpr (by exact_mod_cast (show n < m by omega))
  change K ≤ Real.exp (b * ((m : ℝ) - n)) / (((m : ℝ) - n) ^ (k : ℝ)) at hm
  rw [Real.rpow_natCast] at hm
  exact (le_div_iff₀ (pow_pos hpos _)).mp hm

/-- Multiplication by a polynomial factor does not increase an upper
exponential rate. -/
theorem asUpper_limsup_le_of_poly_bound (X : ℤ → ℝ≥0∞) (n : ℤ) {K L a : ℝ}
    (hL : 0 < L)
    (hX : ∀ᶠ m : ℤ in atTop, X m ≤
      ENNReal.ofReal (K * ((m : ℝ) - n) ^ 2 * Real.exp (L * a * ((m : ℝ) - n)))) :
    limsup (fun m : ℤ ↦ ENNReal.log (X m) / (L * ((m : ℝ) - n) : ℝ)) atTop ≤ (a : EReal) := by
  apply (asUpper_limsup_le_iff_exp X n hL).mpr
  intro t ht
  filter_upwards [hX, asUpper_eventually_poly_le_exp n K (L * (t - a))
    (mul_pos hL (sub_pos.mpr ht)) 2] with m hm hpoly
  refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show L * t * ((m : ℝ) - n) =
    L * (t - a) * ((m : ℝ) - n) + L * a * ((m : ℝ) - n) by ring,
    Real.exp_add]
  exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le

/-- A bounded multiple of the maximum of one and a second moment has upper
logarithmic rate at most the second moment's nonnegative upper rate. -/
theorem asUpper_limsup_le_of_compare (X Y : ℤ → ℝ≥0∞) (n : ℤ) {K L a : ℝ}
    (hK : 0 ≤ K) (hL : 0 < L) (ha : 0 ≤ a)
    (hY : limsup (fun m : ℤ ↦ ENNReal.log (Y m) / (L * ((m : ℝ) - n) : ℝ)) atTop ≤ (a : EReal))
    (hXY : ∀ᶠ m : ℤ in atTop, X m ≤ ENNReal.ofReal K * max 1 (Y m)) :
    limsup (fun m : ℤ ↦ ENNReal.log (X m) / (L * ((m : ℝ) - n) : ℝ)) atTop ≤ (a : EReal) := by
  apply (asUpper_limsup_le_iff_exp X n hL).mpr
  intro t ht
  let s := (a + t) / 2
  have hs : a < s := by dsimp [s]; linarith
  have hst : s < t := by dsimp [s]; linarith
  filter_upwards [(asUpper_limsup_le_iff_exp Y n hL).mp hY s hs, hXY,
    asUpper_eventually_poly_le_exp n K (L * (t - s)) (mul_pos hL (sub_pos.mpr hst)) 0,
    eventually_ge_atTop n] with m hym hxm hpoly hm
  have hdepth : 0 ≤ (m : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hm)
  have he : 1 ≤ Real.exp (L * s * ((m : ℝ) - n)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg hL.le (ha.trans hs.le)) hdepth)
  have he' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (L * s * ((m : ℝ) - n))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal he
  simp only [pow_zero, mul_one] at hpoly
  calc
    _ ≤ ENNReal.ofReal K * max 1 (Y m) := hxm
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (Real.exp (L * s * ((m : ℝ) - n))) :=
      mul_le_mul' le_rfl (max_le he' hym)
    _ = ENNReal.ofReal (K * Real.exp (L * s * ((m : ℝ) - n))) :=
      (ENNReal.ofReal_mul hK).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [show L * t * ((m : ℝ) - n) =
        L * (t - s) * ((m : ℝ) - n) + L * s * ((m : ℝ) - n) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le

end AZCondensed.AsUpper
