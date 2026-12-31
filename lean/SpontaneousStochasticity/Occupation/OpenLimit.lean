module

public import SpontaneousStochasticity.Frozen.Defs.PathLaw
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import SpontaneousStochasticity.Killedlimit.GoodSides
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Passage to open-set indicators in discounted occupation -/

public section

namespace SpontaneousStochasticity.Occupation

open Filter Homogenization MarkovProcess MeasureTheory Set Viscous
open scoped BoundedContinuousFunction ENNReal Topology

private theorem occupation_test_tendsto_indicator_path {d : ℕ} (Q U : Set (Vec d))
    (f : ℕ → Vec d →ᵇ ℝ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) x)))
    (w : ContinuousPath (Vec d)) :
    Tendsto (fun n => occupationIntegral Q 1 (f n) w) atTop
      (𝓝 (occupationIntegral Q 1 (U.indicator (fun _ => (1 : ℝ))) w)) := by
  let S : Set ℝ := {t | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w}
  let W (t : ℝ) := Real.exp (-(1 : ℝ) * t)
  have hW : Continuous W := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hS : MeasurableSet S := measurableSet_Ici.inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hI : IntegrableOn W (Ici 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) _
  apply tendsto_integral_of_dominated_convergence W
  · intro n
    exact (hW.mul ((f n).continuous.comp
      (w.continuous.comp continuous_real_toNNReal))).aestronglyMeasurable
  · exact hI.mono_set (fun _ ht => ht.1)
  · intro n
    refine ae_restrict_of_forall_mem hS fun t _ => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le ((f n).norm_coe_le_norm _ |>.trans (hf n))
  · exact ae_of_all _ fun t => tendsto_const_nhds.mul (hlim (w t.toNNReal))

/-- The expected discounted occupation of bounded continuous tests converging
pointwise to an indicator converges to the expected occupation of that set. -/
theorem occupation_test_tendsto_indicator {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpen Q)
    (U : Set (Vec d)) (P : PathLaw d) (f : ℕ → Vec d →ᵇ ℝ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) x))) :
    Tendsto (fun n => ∫ w, occupationIntegral Q 1 (f n) w ∂P.toMeasure) atTop
      (𝓝 (∫ w, occupationIntegral Q 1 (U.indicator (fun _ => (1 : ℝ))) w ∂P.toMeasure)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => (Killedlimit.killedlimit_measurable_occupation Q hQ 1 (f n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    refine ae_of_all _ fun w => ?_
    have hb := Killedlimit.killedlimit_norm_occupation_le Q zero_lt_one (f n) w
    exact hb.trans (by simpa only [div_one] using hf n)
  · exact ae_of_all _ (occupation_test_tendsto_indicator_path Q U f hf hlim)

end SpontaneousStochasticity.Occupation
