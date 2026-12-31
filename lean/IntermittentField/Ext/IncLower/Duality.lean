module

public import IntermittentField.Ext.IncLower.Cutoff
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Duality for the localized increment

For a smooth function, FTC on each segment and translation of the spatial integral
identify the cutoff-weighted increment with the pairing of the directional derivative
and the segment average of the cutoff.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions
open scoped NNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

private theorem incLower_translate_test (c : Vec d) (m : ℤ) {φ F : Vec d → ℝ} {a : Vec d}
    {h : ℝ} (hh : ‖a‖ < h)
    (hφ : ∀ x, (3 : ℝ) ^ m / 2 - h ≤ ‖x - c‖ → φ x = 0) :
    (∫ x in cube c m, φ (x - a) * F x) = ∫ x in cube c m, φ x * F (x + a) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have e := integral_add_right_eq_self (μ := volume) (fun x ↦ φ (x - a) * F x) a
    simpa only [add_sub_cancel_right] using e.symm
  · intro x hx
    rw [mem_cube_iff_norm_sub_lt, not_lt] at hx
    rw [hφ x (by linarith only [hx, norm_nonneg a, hh]), zero_mul]
  · intro x hx
    rw [mem_cube_iff_norm_sub_lt, not_lt] at hx
    have hn := norm_add_le (x - a - c) a
    have ha : x - a - c + a = x - c := by abel
    rw [ha] at hn
    rw [hφ (x - a) (by linarith only [hx, hn, hh]), zero_mul]

/-- The averaged cutoff gives the localized directional derivative pairing on a cube. -/
theorem incLower_segment_duality (c : Vec d) (m : ℤ) {h : ℝ≥0} (hh : 0 < h) {r : ℝ}
    (hr : 0 < r) (hrh : r < h) (v : Vec d) (hv : ‖v‖ ≤ 1) {u : Vec d → ℝ}
    (hu : ContDiff ℝ 1 u) :
    let φ := incLowerCutoff c ((3 : ℝ) ^ m / 2) h
    (∫ x in cube c m, incLowerSegmentAvg φ r v x * fderiv ℝ u x v) =
      ∫ x in cube c m, φ x * ((u (x + r • v) - u x) / r) := by
  intro φ
  have hφ := incLowerCutoff_properties c ((3 : ℝ) ^ m / 2) h hh
  have hD : Continuous (fun x ↦ fderiv ℝ u x v) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcube : IsCompact (closure (cube c m)) := by
    have he : cube c m = Metric.ball c ((3 : ℝ) ^ m / 2) := by
      ext x
      rw [mem_cube_iff_norm_sub_lt, Metric.mem_ball, dist_eq_norm]
    rw [he]
    exact Metric.isBounded_ball.isCompact_closure
  let F (t : ℝ) (x : Vec d) := φ (x - t • v) * fderiv ℝ u x v
  have hprod : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc 0 r)).prod (volume.restrict (cube c m))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hc : Continuous (Function.uncurry F) :=
      (hφ.1.continuous.comp (by fun_prop)).mul (hD.comp continuous_snd)
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod hcube)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc subset_closure)
  have he (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) r) :
      (∫ x in cube c m, F t x) = ∫ x in cube c m, φ x * fderiv ℝ u (x + t • v) v := by
    rw [Set.uIcc_of_le hr.le] at ht
    apply incLower_translate_test c m _ hφ.2.2.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (((mul_le_mul_of_nonneg_left hv ht.1).trans_eq (mul_one t)).trans ht.2).trans_lt hrh
  have hprod' : Integrable (Function.uncurry (fun (t : ℝ) (x : Vec d) ↦
      φ x * fderiv ℝ u (x + t • v) v))
      ((volume.restrict (Set.uIoc 0 r)).prod (volume.restrict (cube c m))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hc : Continuous (fun z : ℝ × Vec d ↦ φ z.2 * fderiv ℝ u (z.2 + z.1 • v) v) :=
      (hφ.1.continuous.comp continuous_snd).mul (hD.comp (by fun_prop))
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod hcube)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc subset_closure)
  have hFTC (x : Vec d) : (∫ t in (0 : ℝ)..r, fderiv ℝ u (x + t • v) v) =
      u (x + r • v) - u x := by
    have h0 : u (x + (0 : ℝ) • v) = u x := by rw [zero_smul, add_zero]
    rw [← h0]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ u (x + t • v))
    · intro t _
      have ht : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
        simpa only [id, one_smul] using (((hasDerivAt_id t).smul_const v).const_add x)
      exact ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t ht
    · exact (hD.comp (by fun_prop)).intervalIntegrable _ _
  have hleft (x : Vec d) : incLowerSegmentAvg φ r v x * fderiv ℝ u x v =
      (∫ t in (0 : ℝ)..r, F t x) / r := by
    simp only [incLowerSegmentAvg, F, intervalIntegral.integral_mul_const]
    ring
  simp_rw [hleft, integral_div]
  rw [← intervalIntegral_integral_swap hprod, intervalIntegral.integral_congr he,
    intervalIntegral_integral_swap hprod']
  simp_rw [intervalIntegral.integral_const_mul, hFTC]
  rw [← integral_div]
  simp_rw [mul_div_assoc]

end

end IntermittentField
