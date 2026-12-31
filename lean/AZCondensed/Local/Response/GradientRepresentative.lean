module

public import Homogenization.Sobolev.L2Ambient
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Algsuperdiff.Section5.Support.BallAverage
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The shrinking-average representative of a random L² field on an open set. -/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ} {U : Set (Vec d)}

private theorem measurableSet_euclideanBall_pairs (r : ℝ) :
    MeasurableSet {p : Vec d × Vec d | p.2 ∈ euclideanBall p.1 r} := by
  change MeasurableSet {p : Vec d × Vec d | vecNormSq (p.2 - p.1) < r ^ 2}
  have h : Continuous (fun p : Vec d × Vec d ↦ vecNormSq (p.2 - p.1)) := by
    unfold vecNormSq vecDot
    fun_prop
  exact measurableSet_lt h.measurable measurable_const

private theorem eventually_euclideanBall_subset (hU : IsOpen U) {x : Vec d} (hx : x ∈ U) :
    ∀ᶠ n : ℕ in atTop, euclideanBall x ((n : ℝ) + 1)⁻¹ ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hr
  refine ht.mono fun n hn y hy ↦ hsub ?_
  exact Metric.ball_subset_ball (le_of_lt (by simpa only [one_div] using hn))
    (euclideanBall_subset_metricBall (by positivity) hy)

/-- Shrinking Euclidean ball averages give a jointly measurable representative
on the open domain of a strongly measurable scalar L² field. -/
theorem measurable_shrinkingAverageLimit_L2 {Ω : Type*} [MeasurableSpace Ω]
    (hU : IsOpen U) [IsFiniteMeasure (volumeMeasureOn U)]
    (f : Ω → ScalarL2 U) (hf : StronglyMeasurable f) :
    Measurable (fun p : Ω × U ↦ shrinkingAverageLimit (f p.1) p.2.1) := by
  borelize (ScalarL2 U : Type)
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (ScalarL2 U) := Lp.SecondCountableTopology
  let A (n : ℕ) (g : ScalarL2 U) (x : Vec d) : ℝ :=
    (volume (euclideanBall x ((n : ℝ) + 1)⁻¹)).toReal⁻¹ *
      scalarL2SetIntegralCLM (euclideanBall x ((n : ℝ) + 1)⁻¹)
        (isOpen_euclideanBall _ _).measurableSet g
  have hc (n : ℕ) (x : Vec d) : Continuous (fun g ↦ A n g x) :=
    continuous_const.mul (ContinuousLinearMap.continuous _)
  have hm (n : ℕ) (g : ScalarL2 U) : Measurable (A n g) := by
    let B : Set (Vec d × Vec d) := {p | p.2 ∈ euclideanBall p.1 ((n : ℝ) + 1)⁻¹}
    have hB : MeasurableSet B := measurableSet_euclideanBall_pairs _
    have hV : Measurable (fun x : Vec d ↦ volume (euclideanBall x ((n : ℝ) + 1)⁻¹)) := by
      have h := (measurable_const.indicator hB :
        Measurable (B.indicator fun _ ↦ (1 : ℝ≥0∞))).lintegral_prod_right' (ν := volume)
      convert h using 1
      funext x
      rw [← lintegral_indicator_one (isOpen_euclideanBall _ _).measurableSet]
      rfl
    rw [show A n g = fun x ↦ (volume (euclideanBall x ((n : ℝ) + 1)⁻¹)).toReal⁻¹ *
        ∫ y in euclideanBall x ((n : ℝ) + 1)⁻¹, g y ∂volumeMeasureOn U by
          funext x; exact congrArg (_ * ·) (scalarL2SetIntegralCLM_apply _ _ g)]
    refine hV.ennreal_toReal.inv.mul ?_
    have hg : StronglyMeasurable (g : Vec d → ℝ) := Lp.stronglyMeasurable g
    have H := ((hg.comp_measurable measurable_snd).indicator hB).integral_prod_right'
      (ν := volumeMeasureOn U)
    convert H.measurable using 1
    funext x
    rw [← integral_indicator (isOpen_euclideanBall _ _).measurableSet]
    rfl
  have hlim : StronglyMeasurable (fun p : Ω × U ↦
      limUnder atTop (fun n ↦ A n (f p.1) p.2.1)) := by
    apply StronglyMeasurable.limUnder
    intro n
    exact ((measurable_uncurry_of_continuous_of_measurable (hc n) (hm n)).comp
      ((hf.measurable.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))).stronglyMeasurable
  convert hlim.measurable using 1
  funext p
  have he : shrinkingBallAverage (f p.1) p.2.1 =ᶠ[atTop] fun n ↦ A n (f p.1) p.2.1 := by
    filter_upwards [eventually_euclideanBall_subset hU p.2.2] with n hn
    unfold shrinkingBallAverage A
    rw [scalarL2SetIntegralCLM_apply, setAverage_eq, smul_eq_mul, measureReal_def]
    have hμ : (volumeMeasureOn U).restrict (euclideanBall p.2.1 ((n : ℝ) + 1)⁻¹) =
        volume.restrict (euclideanBall p.2.1 ((n : ℝ) + 1)⁻¹) := by
      change (volume.restrict U).restrict _ = _
      rw [Measure.restrict_restrict (isOpen_euclideanBall _ _).measurableSet, Set.inter_eq_left.mpr hn]
    rw [hμ]
  exact congrArg lim (Filter.map_congr he)

/-- Two almost-everywhere equal fields have identical shrinking-average
candidates at every interior point of their domain. -/
theorem shrinkingAverageLimit_congr_ae_on (hU : IsOpen U) {x : Vec d} (hx : x ∈ U)
    {f g : Vec d → ℝ} (hfg : f =ᵐ[volume.restrict U] g) :
    shrinkingAverageLimit f x = shrinkingAverageLimit g x := by
  have he : shrinkingBallAverage f x =ᶠ[atTop] shrinkingBallAverage g x := by
    filter_upwards [eventually_euclideanBall_subset hU hx] with n hn
    unfold shrinkingBallAverage
    rw [setAverage_eq, setAverage_eq, integral_congr_ae (ae_mono (Measure.restrict_mono hn le_rfl) hfg)]
  exact congrArg lim (Filter.map_congr he)

end AZCondensed.Local.Response
