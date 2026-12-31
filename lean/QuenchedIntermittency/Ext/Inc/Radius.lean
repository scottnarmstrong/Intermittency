module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.EReal.Inv

/-!
# Passing from triadic shells to positive radii

Radius and logarithmic comparison tools for the proof of Theorem 3.13
(`sections/06-zero.tex:38–44`).
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace QuenchedIntermittency.Inc

/-- An eventual estimate valid throughout each triadic shell holds as the radius decreases to zero. -/
theorem qiinc_eventually_of_triadic {R : ℝ} {P : Ioc 0 R → Prop}
    (h : ∀ᶠ N : ℤ in atTop, ∀ r : Ioc 0 R,
      (3 : ℝ) ^ (-N - 1) ≤ r.val → r.val < (3 : ℝ) ^ (-N) → P r) :
    ∀ᶠ r : Ioc 0 R in comap Subtype.val (𝓝[>] (0 : ℝ)), P r := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < (3 : ℝ) ^ (-K) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0 : ℝ) < 3 ^ (-K) from zpow_pos (by norm_num) _))
  filter_upwards [hsmall.comap (Subtype.val : Ioc 0 R → ℝ)] with r hr
  let j : ℤ := ⌊Real.logb 3 r.val⌋
  have hlo : (3 : ℝ) ^ j ≤ r.val := by
    rw [← Real.rpow_intCast]
    exact (Real.le_logb_iff_rpow_le (by norm_num) r.property.1).1 (Int.floor_le _)
  have hhi : r.val < (3 : ℝ) ^ (j + 1) := by
    rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one]
    exact (Real.logb_lt_iff_lt_rpow (by norm_num) r.property.1).1 (Int.lt_floor_add_one _)
  have hj : j < -K := by
    by_contra! hle
    exact hr.not_ge ((zpow_le_zpow_right₀ (by norm_num) hle).trans hlo)
  have hn : K ≤ -j - 1 := by omega
  have he : -(-j - 1) = j + 1 := by omega
  exact hK _ hn r (by simpa only [he, add_sub_cancel_right] using hlo)
    (by simpa only [he] using hhi)

private theorem qiinc_log_rpow_div {r : ℝ} (hr : 0 < r) (hr' : r < 1) (a : ℝ) :
    ENNReal.log (ENNReal.ofReal (r ^ a)) * ((Real.log r)⁻¹ : ℝ) = (a : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hr _), Real.log_rpow hr, ← EReal.coe_mul,
    mul_assoc, mul_inv_cancel₀ (Real.log_neg hr hr').ne, mul_one]

/-- At positive radii below one, the negative logarithmic denominator reverses the order
of the upper and lower power bounds. The equivalences include zero moments. -/
theorem qiinc_logSlope_bounds_iff {r : ℝ} (hr : 0 < r) (hr' : r < 1) {x : ℝ≥0∞} {a : ℝ} :
    ((a : EReal) ≤ ENNReal.log x * ((Real.log r)⁻¹ : ℝ) ↔ x ≤ ENNReal.ofReal (r ^ a)) ∧
    (ENNReal.log x * ((Real.log r)⁻¹ : ℝ) ≤ (a : EReal) ↔ ENNReal.ofReal (r ^ a) ≤ x) := by
  have hlog := Real.log_neg hr hr'
  have hneg : ((Real.log r)⁻¹ : ℝ) ≤ 0 := inv_nonpos.mpr hlog.le
  have hreverse (u v : EReal) :
      u * ((Real.log r)⁻¹ : ℝ) ≤ v * ((Real.log r)⁻¹ : ℝ) ↔ v ≤ u := by
    refine ⟨fun h ↦ ?_, fun h ↦ EReal.mul_le_mul_of_nonpos_right h (EReal.coe_nonpos.mpr hneg)⟩
    have hm := EReal.mul_le_mul_of_nonpos_right h (EReal.coe_nonpos.mpr hlog.le)
    simpa only [mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hlog.ne, EReal.coe_one, mul_one] using hm
  rw [← qiinc_log_rpow_div hr hr' a, hreverse, hreverse, ENNReal.log_le_log_iff, ENNReal.log_le_log_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

end QuenchedIntermittency.Inc
