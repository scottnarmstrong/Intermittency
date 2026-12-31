module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import QuenchedIntermittency.Ext.Inc.Upper
import ScalarMultifractal.Thin.Trees.Local

/-!
# Logarithmic slopes at zero

Real-variable facts for `sections/14-forced.tex:163-171` (printed Section 13). The slope
`log F(r) / log r`, in the extended reals, tends to `a` as `r ↓ 0` if and only if
`r^{a+ε} ≤ F(r) ≤ r^{a-ε}` for small `r`, for every `ε > 0`. Consequences: the slope of `F / G²`,
and the lower bound of a mean by an almost sure lower bound on an event.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- The slope of `F` at zero is `a` if and only if `F` lies between the powers `r^{a ± ε}` for small
`r`. -/
theorem tendsto_log_slope_iff {F : ℝ → ℝ≥0∞} {a : ℝ} :
    Tendsto (fun r ↦ ENNReal.log (F r) * (((Real.log r)⁻¹ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (a : EReal)) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (r ^ (a + ε)) ≤ F r ∧
        F r ≤ ENNReal.ofReal (r ^ (a - ε)) := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.2 (sub_lt_self a hε))),
      h.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right a hε))),
      Ioo_mem_nhdsGT one_pos] with r h1 h2 hr
    have hb := fun b ↦ QuenchedIntermittency.Inc.qiinc_logSlope_bounds_iff (x := F r)
      (a := b) hr.1 hr.2
    exact ⟨(hb _).2.1 h2.le, (hb _).1.1 h1.le⟩
  · intro h
    have h1 := QuenchedIntermittency.Inc.qiinc_tendsto_of_power_bounds (I :=
      fun r ↦ F r.val) fun ε hε ↦
      tendsto_comap.eventually (h ε hε)
    rw [← map_comap_of_mem (m := (Subtype.val : Ioc (0 : ℝ) ((3 : ℝ) ^ (-4 : ℤ)) → ℝ)) (f :=
      𝓝[>] (0 : ℝ))
      (by rw [Subtype.range_coe]; exact Ioc_mem_nhdsGT (by positivity))]
    exact tendsto_map'_iff.2 h1

/-- A lower limit of the slope gives upper power bounds. -/
theorem eventually_le_rpow_of_le_liminf {F : ℝ → ℝ≥0∞} {a : ℝ}
    (h : (a : EReal) ≤ liminf (fun r ↦ ENNReal.log (F r) * (((Real.log r)⁻¹ : ℝ) : EReal)) (𝓝[>] 0))
    {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ r : ℝ in 𝓝[>] 0, F r ≤ ENNReal.ofReal (r ^ (a - ε)) := by
  filter_upwards
    [eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.2 (sub_lt_self a hε)).trans_le h),
    Ioo_mem_nhdsGT one_pos] with r h1 hr
  exact (QuenchedIntermittency.Inc.qiinc_logSlope_bounds_iff hr.1 hr.2).1.1 h1.le

/-- **The slope of `F / G²` against `log (1/r)`.** Both functions are positive and finite for small
`r`, so the quotient in `[0, ∞]` is the quotient of real numbers there. -/
theorem tendsto_log_slope_div_sq {F G : ℝ → ℝ≥0∞} {a b : ℝ}
    (hF : Tendsto (fun r ↦ ENNReal.log (F r) * (((Real.log r)⁻¹ : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (a : EReal)))
    (hG : Tendsto (fun r ↦ ENNReal.log (G r) * (((Real.log r)⁻¹ : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (b : EReal))) :
    (∀ᶠ r in 𝓝[>] 0, (0 < F r ∧ F r < ⊤) ∧ 0 < G r ∧ G r < ⊤) ∧
    Tendsto (fun r ↦ ENNReal.log (F r / G r ^ 2) * (((Real.log r⁻¹)⁻¹ : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 ((2 * b - a : ℝ) : EReal)) := by
  rw [tendsto_log_slope_iff] at hF hG
  constructor
  · filter_upwards [hF 1 one_pos, hG 1 one_pos, self_mem_nhdsWithin] with r h1 h2 hr
    exact ⟨⟨(ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).trans_le h1.1,
      h1.2.trans_lt ENNReal.ofReal_lt_top⟩,
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).trans_le h2.1,
        h2.2.trans_lt ENNReal.ofReal_lt_top⟩
  · have key : Tendsto (fun r ↦ ENNReal.log (F r / G r ^ 2) * (((Real.log r)⁻¹ : ℝ) : EReal))
      (𝓝[>] 0)
        (𝓝 ((a - 2 * b : ℝ) : EReal)) := by
      refine tendsto_log_slope_iff.2 fun ε hε ↦ ?_
      filter_upwards [hF (ε / 3) (by positivity), hG (ε / 3) (by positivity), self_mem_nhdsWithin]
        with r h1 h2 hr
      have hr : 0 < r := hr
      have e (s t : ℝ) : ENNReal.ofReal (r ^ (s - 2 * t)) = ENNReal.ofReal (r ^ s) / ENNReal.ofReal
        (r ^ t) ^ 2 := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
          Real.rpow_sub hr,
          ← Real.rpow_natCast (r ^ t), ← Real.rpow_mul hr.le, mul_comm t, Nat.cast_ofNat]
      rw [show a - 2 * b + ε = a + ε / 3 - 2 * (b - ε / 3) by ring,
        show a - 2 * b - ε = a - ε / 3 - 2 * (b + ε / 3) by ring, e, e]
      exact ⟨ENNReal.div_le_div h1.1 (pow_le_pow_left' h2.2 2),
        ENNReal.div_le_div h1.2 (pow_le_pow_left' h2.1 2)⟩
    have h := ((continuous_neg (G := EReal)).tendsto _).comp key
    rw [← EReal.coe_neg, neg_sub] at h
    refine h.congr fun r ↦ ?_
    simp only [Function.comp_apply, Real.log_inv, inv_neg, EReal.coe_neg, mul_neg]

/-- **From an almost sure lower bound on an event to the mean** (`sections/14-forced.tex:168`). If
almost surely on an event `E` of positive probability `X_r ≥ r^b` for small `r`, then
`𝔼 X_r ≥ r^{b+ε}` for small `r`. -/
theorem eventually_rpow_le_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ≥0∞} (hX : ∀ r, AEMeasurable (X r) P) {E : Set Ω} (hE : 0 < P E) {b : ℝ}
    (h : ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (r ^ b) ≤ X r ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (r ^ (b + ε)) ≤ ∫⁻ ω, X r ω ∂P := by
  -- the event on which the bound holds below `1 / (n + 1)`
  let A : ℕ → Set Ω := fun n ↦ {ω | ∀ r ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)), ENNReal.ofReal (r ^ b) ≤
    X r ω}
  have hA : P E ≤ P (⋃ n, A n) := by
    refine measure_mono_ae (h.mono fun ω hω hωE ↦ ?_)
    obtain ⟨t, ht, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hω hωE)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < t from ht)
    exact mem_iUnion.2 ⟨n, fun r hr ↦ hs ⟨hr.1, hr.2.trans hn⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, 0 < P (A n) := by
    by_contra! h0
    exact (hE.trans_le hA).ne' (measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (h0 n))
  have hc : 0 < (P (A n)).toReal := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  filter_upwards [Thin.Trees.eventually_const_mul_rpow_le (P (A n)).toReal⁻¹
    (lt_add_of_pos_right b hε),
    Ioo_mem_nhdsGT (Nat.one_div_pos_of_nat (α := ℝ) (n := n))] with r h1 hr
  rw [inv_mul_le_iff₀ hc] at h1
  calc ENNReal.ofReal (r ^ (b + ε)) ≤ ENNReal.ofReal ((P (A n)).toReal * r ^ b) :=
         ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (r ^ b) * P (A n) := by
        rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
    _ ≤ ENNReal.ofReal (r ^ b) * P {ω | ENNReal.ofReal (r ^ b) ≤ X r ω} :=
        mul_le_mul' le_rfl (measure_mono fun ω hω ↦ hω r hr)
    _ ≤ _ := mul_meas_ge_le_lintegral₀ (hX r) _

end ScalarMultifractal.Forced
