module

public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderInteriorGrad
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Lebesgue differentiation on the Euclidean balls used for fresh gradients. -/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ}

private theorem setAverage_euclideanBall_eq (f : Vec d → ℝ) (x : Vec d) {r : ℝ} (hr : 0 < r) :
    (⨍ y in euclideanBall x r, f y ∂volume) =
      ⨍ y in Metric.ball (toEuc x) r, f (toEuc.symm y) ∂volume := by
  have hp : toEuc ⁻¹' Metric.ball (toEuc x) r = euclideanBall x r := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using preimage_ball_toEuc (toEuc x) hr
  rw [← hp, setAverage_eq, setAverage_eq, measureReal_def, measureReal_def,
    (measurePreserving_toEuc d).measure_preimage measurableSet_ball.nullMeasurableSet]
  congr 1
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    (measurePreserving_toEuc d).setIntegral_preimage_emb (measurableEmbedding_toEuc d)
      (fun y ↦ f (toEuc.symm y)) (Metric.ball (toEuc x) r)

private theorem ae_tendsto_euclideanBallAverage {f : Vec d → ℝ}
    (hf : Integrable f volume) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      Tendsto (shrinkingBallAverage f x) atTop (𝓝 (f x)) := by
  let 𝔼 := EuclideanSpace ℝ (Fin d)
  let e : Vec d ≃L[ℝ] 𝔼 := toEuc
  let h (y : 𝔼) := f (e.symm y)
  have he := measurePreserving_toEuc d
  have hhi : Integrable h volume := by
    apply (he.integrable_comp_emb (measurableEmbedding_toEuc d)).1
    simpa only [Function.comp_def, h, ← show e = toEuc from rfl, e.symm_apply_apply] using hf
  have hAE := (Besicovitch.vitaliFamily (volume : Measure 𝔼)).ae_tendsto_average hhi.locallyIntegrable
  have hmap : ∀ᵐ x ∂(volume : Measure (Vec d)).map (toEuc : Vec d → 𝔼),
      Tendsto (fun a ↦ ⨍ y in a, h y ∂volume)
        ((Besicovitch.vitaliFamily (volume : Measure 𝔼)).filterAt x) (𝓝 (h x)) := by
    rw [he.map_eq]
    exact hAE
  filter_upwards [(measurableEmbedding_toEuc d).ae_map_iff.1 hmap] with x hx
  have hc := hx.comp (Besicovitch.tendsto_filterAt (volume : Measure 𝔼) (toEuc x))
  have hs : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun _ ↦ by exact Set.mem_Ioi.2 (by positivity))
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht := hc.comp hs
  rw [show h (toEuc x) = f x from congrArg f (e.symm_apply_apply x)] at ht
  apply ht.congr
  intro n
  have hr : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  have hae : Metric.ball (toEuc x) ((n : ℝ) + 1)⁻¹ =ᵐ[(volume : Measure 𝔼)]
      Metric.closedBall (toEuc x) ((n : ℝ) + 1)⁻¹ := by
    rw [ae_eq_set, Set.sdiff_eq_empty.2 Metric.ball_subset_closedBall, Metric.closedBall_sdiff_ball]
    exact ⟨measure_empty, Measure.addHaar_sphere_of_ne_zero volume _ hr.ne'⟩
  exact ((setAverage_euclideanBall_eq f x hr).trans (setAverage_congr hae)).symm

/-- On an open set, the shrinking-average candidate agrees almost everywhere
with any integrable weak representative. -/
theorem shrinkingAverageLimit_ae_eq_on {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} (hf : IntegrableOn f U volume) :
    shrinkingAverageLimit f =ᵐ[volume.restrict U] f := by
  have hi := hf.integrable_indicator hU.measurableSet
  filter_upwards [ae_mono Measure.restrict_le_self (ae_tendsto_euclideanBallAverage hi),
    ae_restrict_mem hU.measurableSet] with x hx hxU
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x hxU
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hr
  have hseq : shrinkingBallAverage (U.indicator f) x =ᶠ[atTop] shrinkingBallAverage f x := by
    filter_upwards [ht] with n hn
    unfold shrinkingBallAverage
    refine setAverage_congr_fun (isOpen_euclideanBall _ _).measurableSet
      (Eventually.of_forall fun y hy ↦ Set.indicator_of_mem (hsub ?_) _)
    exact Metric.ball_subset_ball (le_of_lt (by simpa only [one_div] using hn))
      (euclideanBall_subset_metricBall (by positivity) hy)
  exact ((hx.congr' hseq).limUnder_eq).trans (Set.indicator_of_mem hxU _)

end AZCondensed.Local.Response
