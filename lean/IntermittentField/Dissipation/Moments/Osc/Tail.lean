module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-! # Exponential moments from upper tails -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IntermittentField

/-- An exponential upper tail controls the exponential moment at half its decay rate. -/
theorem osc_lintegral_exp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : 2 * a ≤ b)
    (htail : ∀ t : ℝ, 0 ≤ t → μ {ω | t < X ω} ≤ ENNReal.ofReal (2 * Real.exp (-b * t))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * X ω)) ∂μ ≤ 3 := by
  let g (t : ℝ) := a * Real.exp (a * t)
  have hg : Continuous g := by unfold g; fun_prop
  have hg₀ (t : ℝ) : 0 ≤ g t := mul_nonneg ha (Real.exp_pos _).le
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall hX₀) hX.aemeasurable
    (fun t _ ↦ hg.intervalIntegrable 0 t) (Filter.Eventually.of_forall hg₀)
  have hprimitive (x : ℝ) : (∫ t in 0..x, g t) = Real.exp (a * x) - 1 := by
    have hderiv (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (a * t)) (g t) t := by
      simpa only [g, id_eq, mul_one, mul_comm] using ((hasDerivAt_id t).const_mul a).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hg.intervalIntegrable _ _), mul_zero, Real.exp_zero]
  have hpos (ω : Ω) : 0 ≤ Real.exp (a * X ω) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha (hX₀ ω)))
  have hsplit (ω : Ω) : ENNReal.ofReal (Real.exp (a * X ω)) =
      1 + ENNReal.ofReal (Real.exp (a * X ω) - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hpos ω)]
    congr 1
    ring
  simp_rw [hprimitive] at hlayer
  simp_rw [hsplit]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hlayer]
  suffices hh : (∫⁻ t in Ioi (0 : ℝ), μ {ω | t < X ω} * ENNReal.ofReal (g t)) ≤ 2 by
    exact le_trans (add_le_add_right hh 1) (show (1 : ℝ≥0∞) + 2 ≤ 3 by norm_num)
  let f (t : ℝ) := (2 * a) * Real.exp ((a - b) * t)
  have hf : IntegrableOn f (Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith : a - b < 0) 0).const_mul _
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine (mul_le_mul' (htail t (le_of_lt ht)) le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold f g
      rw [show (a - b) * t = -b * t + a * t by ring, Real.exp_add]
      ring
    _ = ENNReal.ofReal ((2 * a) / (b - a)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall
        fun t ↦ show 0 ≤ f t from mul_nonneg (by positivity) (Real.exp_pos _).le)]
      unfold f
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : a - b < 0),
        mul_zero, Real.exp_zero]
      rw [show a - b = -(b - a) by ring, div_neg, neg_div, neg_neg, mul_one_div]
    _ ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ (by linarith : 0 < b - a)]
      linarith

end IntermittentField
