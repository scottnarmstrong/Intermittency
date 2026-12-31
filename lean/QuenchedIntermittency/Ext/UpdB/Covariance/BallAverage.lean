module

public import AnomalousScaling.Fresh.Shell.Stationary
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Averages of a stationary kernel over large balls

For an integrable continuous `K`, `|B_R|⁻¹ ∫_{B_R} ∫_{B_R} K(x - y) dx dy → ∫ K` as `R → ∞`
(the limit in Step D1, `sections/13-bshells.tex:173`). The proof rescales the outer variable to the
unit ball and uses dominated convergence twice.
-/

public section

open MeasureTheory Filter Homogenization
open scoped Topology Pointwise

namespace QuenchedIntermittency.Covariance

variable {d : ℕ}

theorem volume_euclideanBall_lt_top (R : ℝ) : volume (euclideanBall (0 : Vec d) R) < ⊤ := by
  refine (measure_mono (euclideanBall_subset_euclideanClosedBall_abs 0 R)).trans_lt ?_
  exact (measure_mono (euclideanClosedBall_subset_metricClosedBall (abs_nonneg R))).trans_lt
    (isCompact_closedBall _ _).measure_lt_top

private theorem smul_unitBall {R : ℝ} (hR : 0 < R) :
    R • euclideanBall (0 : Vec d) 1 = euclideanBall 0 R := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', ← affine_mem_euclideanBall_iff_of_pos 0 _ hR,
    smul_inv_smul₀ hR.ne', add_zero]

private theorem ballAverage_rescale (K : Vec d → ℝ) {R : ℝ} (hR : 0 < R) :
    (volume (euclideanBall (0 : Vec d) R)).toReal⁻¹ *
        ∫ y in euclideanBall (0 : Vec d) R, ∫ x in euclideanBall (0 : Vec d) R, K (x - y) =
      (volume (euclideanBall (0 : Vec d) 1)).toReal⁻¹ *
        ∫ u in euclideanBall (0 : Vec d) 1, ∫ x in euclideanBall (0 : Vec d) R, K (x - R • u) := by
  rw [Measure.setIntegral_comp_smul_of_pos volume
    (fun y ↦ ∫ x in euclideanBall (0 : Vec d) R, K (x - y)) _ hR, smul_unitBall hR,
    ← smul_unitBall hR, Measure.addHaar_smul_of_nonneg _ hR.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), mul_inv, smul_eq_mul]
  ring

private theorem tendsto_translatedBall {K : Vec d → ℝ} (hK : Integrable K) (hKc : Continuous K)
    {u : Vec d} (hu : u ∈ euclideanBall (0 : Vec d) 1) :
    Tendsto (fun R : ℝ ↦ ∫ x in euclideanBall (0 : Vec d) R, K (x - R • u)) atTop
      (𝓝 (∫ z, K z)) := by
  have hshift (R : ℝ) : ∫ x in euclideanBall (0 : Vec d) R, K (x - R • u) =
      ∫ z, (euclideanBall (0 : Vec d) R).indicator (fun x ↦ K (x - R • u)) (z + R • u) := by
    rw [integral_add_right_eq_self
      ((euclideanBall (0 : Vec d) R).indicator fun x ↦ K (x - R • u)) (R • u),
      integral_indicator (isOpen_euclideanBall 0 R).measurableSet]
  simp only [hshift]
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖K z‖) ?_ ?_ hK.norm ?_
  · refine .of_forall fun R ↦ ?_
    exact (((hKc.comp (continuous_id.sub continuous_const)).measurable.indicator
      (isOpen_euclideanBall 0 R).measurableSet).comp
        (measurable_id.add_const (R • u))).aestronglyMeasurable
  · refine .of_forall fun R ↦ .of_forall fun z ↦ ?_
    refine (norm_indicator_le_norm_self _ _).trans_eq ?_
    simp
  · refine .of_forall fun z ↦ tendsto_const_nhds.congr' ?_
    have hlim : Tendsto (fun R : ℝ ↦ R⁻¹ • z + u) atTop (𝓝 u) := by
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const z).add_const u
    filter_upwards [hlim.eventually ((isOpen_euclideanBall 0 1).mem_nhds hu),
      eventually_gt_atTop 0] with R hR hR0
    have hmem : z + R • u ∈ euclideanBall (0 : Vec d) R := by
      have := (affine_mem_euclideanBall_iff_of_pos 0 _ hR0).2 hR
      rwa [smul_add, smul_inv_smul₀ hR0.ne', add_zero] at this
    rw [Set.indicator_of_mem hmem, add_sub_cancel_right]

/-- The normalized double integral of `K(x - y)` over `B_R × B_R` tends to `∫ K`. -/
theorem tendsto_ballAverage {K : Vec d → ℝ} (hK : Integrable K) (hKc : Continuous K) :
    Tendsto (fun R : ℝ ↦ (volume (euclideanBall (0 : Vec d) R)).toReal⁻¹ *
        ∫ y in euclideanBall (0 : Vec d) R, ∫ x in euclideanBall (0 : Vec d) R, K (x - y))
      atTop (𝓝 (∫ z, K z)) := by
  have hfin : IsFiniteMeasure (volume.restrict (euclideanBall (0 : Vec d) 1)) :=
    ⟨by simpa using volume_euclideanBall_lt_top 1⟩
  have hvol : (volume (euclideanBall (0 : Vec d) 1)).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((isOpen_euclideanBall 0 1).measure_pos volume
      (euclideanBall_nonempty 0 one_pos)).ne' (volume_euclideanBall_lt_top 1).ne).ne'
  have hlim : Tendsto (fun R : ℝ ↦ ∫ u in euclideanBall (0 : Vec d) 1,
      ∫ x in euclideanBall (0 : Vec d) R, K (x - R • u)) atTop
      (𝓝 (∫ _ in euclideanBall (0 : Vec d) 1, ∫ z, K z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ∫ z, ‖K z‖) ?_ ?_
      (integrable_const _) ?_
    · refine .of_forall fun R ↦ ?_
      have hc : Continuous (Function.uncurry fun u x : Vec d ↦ K (x - R • u)) :=
        hKc.comp (continuous_snd.sub (continuous_fst.const_smul R))
      exact (hc.stronglyMeasurable.integral_prod_right
        (ν := volume.restrict (euclideanBall (0 : Vec d) R))).aestronglyMeasurable
    · refine .of_forall fun R ↦ .of_forall fun u ↦ ?_
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_le_integral (hK.comp_sub_right (R • u)).norm
        (.of_forall fun _ ↦ norm_nonneg _)).trans_eq ?_
      exact integral_sub_right_eq_self (fun z ↦ ‖K z‖) (R • u)
    · exact (ae_restrict_iff' (isOpen_euclideanBall 0 1).measurableSet).2
        (.of_forall fun u hu ↦ tendsto_translatedBall hK hKc hu)
  have h := hlim.const_mul (volume (euclideanBall (0 : Vec d) 1)).toReal⁻¹
  rw [setIntegral_const, Measure.real, smul_eq_mul, inv_mul_cancel_left₀ hvol] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact (ballAverage_rescale K hR).symm

end QuenchedIntermittency.Covariance
