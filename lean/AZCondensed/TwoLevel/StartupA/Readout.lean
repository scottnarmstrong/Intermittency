module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Series.ShellSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! # Measurability of the startup solution readouts

Adapted from `AnomalousScaling/Ext/Increment/Measurable.lean`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal RealInnerProductSpace Topology

namespace AZCondensed.Startup

variable {d : ℕ}

private theorem startup_coeffField_measurable (ν : ℝ) (m : ℤ) :
    Measurable (coeffField (d := d) ν m) := by
  apply measurable_of_restrict_of_restrict_compl (Cutoff.measurableSet_lowerTailGoodSet d)
  · change Measurable (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val)
    have h : (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val) =
        Cutoff.coefficientCutoff ν m := funext fun ω ↦ dite_eq_left ω.property
    rw [h]
    exact Cutoff.measurable_coefficientCutoff ν m
  · have h : (Cutoff.lowerTailGoodSet d)ᶜ.domRestrict (coeffField ν m) =
        fun _ ↦ RegCoeffField.constRegCoeffField (ν • (1 : Mat d)) :=
      funext fun ω ↦ dite_eq_right ω.property
    rw [h]
    exact measurable_const

/-- The spatial mean on a measurable subregion is measurable in the shells. -/
theorem startup_measurable_average (M : ABKModel d) (m : ℤ) (ξ : Vec d)
    {B : Set (Vec d)} (hB : MeasurableSet B) (hBU : B ⊆ cube (0 : Vec d) m) :
    Measurable (fun ω ↦ volumeAverage B (harmonicCubeFun M 0 m ω ξ)) := by
  let := neZero_of_model M
  let U := cube (0 : Vec d) m
  have hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain 0 m).1, (Model.cube_isDomain 0 m).2.1⟩
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let a := coeffField (d := d) M.nu m
  let ha (ω : ℤ → ShellField d) := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2
  let w (ω : ℤ → ShellField d) := solutionZeroTrace U hU (a ω) (ha ω) ξ 0
  have hc (ω : ℤ → ShellField d) := (Model.shell_series_ae M).2 ω m
  have hw : StronglyMeasurable w := Model.stronglyMeasurable_solutionZeroTrace_continuous
    M.nu_pos hU (fun ω ↦ a ω) (fun ω ↦ (hc ω).1) (fun ω ↦ (hc ω).2)
    (fun x _ ↦ measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
      (measurable_apply_entry x i j).comp (startup_coeffField_measurable M.nu m))
    ha (fun _ ↦ ξ) measurable_const
  let χ : ScalarL2 U := indicatorConstLp 2 hB (measure_ne_top (volumeMeasureOn U) B) 1
  have h (ω : ℤ → ShellField d) : volumeAverage B (harmonicCubeFun M 0 m ω ξ) =
      (volume B).toReal⁻¹ * ((∫ y in B, vecDot ξ y) + ⟪χ, ZeroTraceSobolev.toL2 (w ω)⟫) := by
    rw [show ⟪χ, ZeroTraceSobolev.toL2 (w ω)⟫ =
        ∫ y in B, ZeroTraceSobolev.toL2 (w ω) y ∂volumeMeasureOn U from
      L2.inner_indicatorConstLp_one hB (measure_ne_top _ _) _]
    change _ = _ * (_ + ∫ y, ZeroTraceSobolev.toL2 (w ω) y ∂(volume.restrict U).restrict B)
    rw [Measure.restrict_restrict hB, Set.inter_eq_left.2 hBU]
    unfold volumeAverage
    congr 1
    exact integral_add
      (IntegrableOn.mono_set ((vecDot_memLp_cube ξ 0 m).integrable one_le_two) hBU)
      (IntegrableOn.mono_set ((Lp.memLp (ZeroTraceSobolev.toL2 (w ω))).integrable one_le_two) hBU)
  simp_rw [h]
  exact ((continuous_const.inner continuous_id).comp_stronglyMeasurable
    (ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable hw)).measurable.const_add _ |>.const_mul _

private theorem startup_measurable_point (M : ABKModel d) (m : ℤ) (ξ : Vec d)
    (x : cube (0 : Vec d) m) :
    Measurable (fun ω ↦ shrinkingAverageLimit (harmonicCubeFun M 0 m ω ξ) x.1) := by
  let U := cube (0 : Vec d) m
  let F (ω : ℤ → ShellField d) := harmonicCubeFun M 0 m ω ξ
  have hU := (Model.cube_isDomain (0 : Vec d) m).1
  let B (n : ℕ) := U ∩ euclideanBall x.1 ((n : ℝ) + 1)⁻¹
  let A (n : ℕ) (ω : ℤ → ShellField d) := volumeAverage (B n) (F ω)
  refine measurable_of_tendsto_metrizable (f := A) (fun n ↦ ?_) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  · exact startup_measurable_average M m ξ
      (hU.measurableSet.inter (isOpen_euclideanBall _ _).measurableSet) Set.inter_subset_left
  · obtain ⟨s, hs, hsu⟩ := Metric.isOpen_iff.1 hU x.1 x.2
    have hb : euclideanBall x.1 s ⊆ U := fun _ hy ↦ hsu (euclideanBall_subset_metricBall hs hy)
    have hv := harmonicCubeFun_continuousRepresentative M 0 m ω ξ
    have ht := tendsto_shrinkingBallAverage hs (hv.1.mono hb)
      (ae_restrict_of_ae_restrict_of_subset hb hv.2)
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine ht.congr' ?_
    filter_upwards [hlim.eventually (gt_mem_nhds hs)] with n hn
    have hsub : euclideanBall x.1 ((n : ℝ) + 1)⁻¹ ⊆ U :=
      (euclideanBall_subset_euclideanBall (by positivity) hn).trans hb
    simp only [A, B, Set.inter_eq_right.2 hsub, volumeAverage, shrinkingBallAverage,
      setAverage_eq, smul_eq_mul, Measure.real, F]

private theorem startup_measurable_uncurry {Ω : Type*} [MeasurableSpace Ω]
    {U : Set (Vec d)} (v : Ω → Vec d → ℝ)
    (hc : ∀ ω, ContinuousOn (v ω) U) (hm : ∀ x : U, Measurable (fun ω ↦ v ω x.1)) :
    Measurable (fun t : Ω × U ↦ v t.1 t.2.1) := by
  let f (z : U) (ω : Ω) : ℝ := v ω z
  have hf : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ continuousOn_iff_continuous_domRestrict.1 (hc ω)) hm
  exact hf.comp measurable_swap

/-- The spatially continuous representative is jointly measurable on the Dirichlet cube. -/
theorem startup_joint_representative (M : ABKModel d) (m : ℤ) (ξ : Vec d) :
    Measurable (fun t : (ℤ → ShellField d) × cube (0 : Vec d) m ↦
      shrinkingAverageLimit (harmonicCubeFun M 0 m t.1 ξ) t.2.1) :=
  startup_measurable_uncurry (U := cube (0 : Vec d) m)
    (fun ω ↦ shrinkingAverageLimit (harmonicCubeFun M 0 m ω ξ))
    (fun ω ↦ (harmonicCubeFun_continuousRepresentative M 0 m ω ξ).1)
    (startup_measurable_point M m ξ)

/-- The oscillation is measurable on any subcube of the Dirichlet domain. -/
theorem startup_oscillation_measurable (M : ABKModel d) (m i : ℤ) (ξ x : Vec d)
    (hx : cube x i ⊆ cube (0 : Vec d) m) :
    Measurable (fun ω ↦ oscillationScaled i (cube x i) (harmonicCubeFun M 0 m ω ξ)) := by
  let U := cube (0 : Vec d) m
  let V := cube x i
  let F (ω : ℤ → ShellField d) := harmonicCubeFun M 0 m ω ξ
  let v (t : (ℤ → ShellField d) × U) := shrinkingAverageLimit (F t.1) t.2.1
  let e : (ℤ → ShellField d) × U → (ℤ → ShellField d) × Vec d :=
    Prod.map id Subtype.val
  have he : MeasurableEmbedding e :=
    MeasurableEmbedding.id.prodMap
      (MeasurableEmbedding.subtype_coe (Model.cube_isDomain (0 : Vec d) m).1.measurableSet)
  let w := Function.extend e v (fun _ ↦ (0 : ℝ))
  have hw : Measurable w := he.measurable_extend
    (startup_joint_representative M m ξ) measurable_const
  have hav := startup_measurable_average M m ξ
    (Model.cube_isDomain x i).1.measurableSet hx
  have hsq : Measurable (fun t : (ℤ → ShellField d) × Vec d ↦
      (w t - volumeAverage V (F t.1)) ^ 2) :=
    (hw.sub (hav.comp measurable_fst)).pow_const 2
  have hint := (hsq.stronglyMeasurable.integral_prod_right' (ν := volume.restrict V)).measurable
  have h (ω : ℤ → ShellField d) : oscillationScaled i V (F ω) = (3 : ℝ) ^ (-i) *
      Real.sqrt ((volume V).toReal⁻¹ * ∫ z in V, (w (ω, z) - volumeAverage V (F ω)) ^ 2) := by
    unfold oscillationScaled normalizedL2On volumeAverage
    congr 2
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (Model.cube_isDomain x i).1.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hx (harmonicCubeFun_continuousRepresentative M 0 m ω ξ).2]
      with z hz hf
    have hz' : w (ω, z) = v (ω, ⟨z, hx hz⟩) :=
      he.injective.extend_apply v (fun _ ↦ (0 : ℝ)) (ω, ⟨z, hx hz⟩)
    change w (ω, z) = shrinkingAverageLimit (F ω) z at hz'
    rw [hz', hf]
  change Measurable (fun ω ↦ oscillationScaled i V (F ω))
  simp_rw [h]
  exact ((hint.const_mul _).sqrt).const_mul _

end AZCondensed.Startup
