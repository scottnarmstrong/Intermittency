module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Series.ShellSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Joint evaluation of interior continuous solutions

Adapted from `AnomalousScaling/Ext/Increment/Measurable.lean`. The affine slope is allowed to be
measurable in the same parameter as the shells.
-/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace AZCondensed.Increments

variable {d : ℕ}

private theorem measurable_solution_average {Ω : Type*} [MeasurableSpace Ω]
    (m : ℤ) (ξ : Ω → Vec d) (hξ : Measurable ξ)
    (w : Ω → ZeroTraceSobolev (cube (0 : Vec d) m)) (hw : StronglyMeasurable w)
    {B : Set (Vec d)} (hB : MeasurableSet B) (hBU : B ⊆ cube (0 : Vec d) m) :
    Measurable (fun ω ↦ volumeAverage B
      (fun y ↦ vecDot (ξ ω) y + ZeroTraceSobolev.toL2 (w ω) y)) := by
  let U := cube (0 : Vec d) m
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
  let χ : ScalarL2 U := indicatorConstLp 2 hB (measure_ne_top (volumeMeasureOn U) _) 1
  have hA (ω : Ω) : volumeAverage B
      (fun y ↦ vecDot (ξ ω) y + ZeroTraceSobolev.toL2 (w ω) y) = (volume B).toReal⁻¹ *
        ((∫ y in B, vecDot (ξ ω) y) + ⟪χ, ZeroTraceSobolev.toL2 (w ω)⟫) := by
    rw [show ⟪χ, ZeroTraceSobolev.toL2 (w ω)⟫ =
        ∫ y in B, ZeroTraceSobolev.toL2 (w ω) y ∂volumeMeasureOn U from
      L2.inner_indicatorConstLp_one hB (measure_ne_top _ _) _]
    change _ = _ * (_ + ∫ y, ZeroTraceSobolev.toL2 (w ω) y ∂(volume.restrict U).restrict B)
    rw [Measure.restrict_restrict hB, Set.inter_eq_left.2 hBU]
    unfold volumeAverage
    congr 1
    have h1 : IntegrableOn (fun y ↦ vecDot (ξ ω) y) U :=
      (vecDot_memLp_cube (ξ ω) 0 m).integrable one_le_two
    have h2 : IntegrableOn (ZeroTraceSobolev.toL2 (w ω)) U :=
      (Lp.memLp (ZeroTraceSobolev.toL2 (w ω))).integrable one_le_two
    exact integral_add (h1.mono_set hBU) (h2.mono_set hBU)
  have haff : Measurable (fun ω ↦ ∫ y in B, vecDot (ξ ω) y) := by
    have hprod : Measurable (fun t : Ω × Vec d ↦ vecDot (ξ t.1) t.2) := by
      unfold vecDot
      exact Finset.measurable_sum _ fun i _ ↦
        ((measurable_pi_apply i).comp (hξ.comp measurable_fst)).mul
          ((measurable_pi_apply i).comp measurable_snd)
    exact (hprod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict B)).measurable
  simp_rw [hA]
  exact (haff.add ((continuous_const.inner continuous_id).comp_stronglyMeasurable
    (ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable hw)).measurable).const_mul _

private theorem tendsto_increment_averages {U : Set (Vec d)} (hU : IsOpen U)
    {u v : Vec d → ℝ} (hc : ContinuousOn v U) (hae : v =ᵐ[volume.restrict U] u)
    {x : Vec d} (hx : x ∈ U) :
    Tendsto (fun n : ℕ ↦ volumeAverage (U ∩ euclideanBall x ((n : ℝ) + 1)⁻¹) u)
      atTop (𝓝 (v x)) := by
  obtain ⟨s, hs, hsu⟩ := Metric.isOpen_iff.1 hU x hx
  have hb : euclideanBall x s ⊆ U := fun _ hy ↦ hsu (euclideanBall_subset_metricBall hs hy)
  have ht := tendsto_shrinkingBallAverage hs (hc.mono hb)
    (ae_restrict_of_ae_restrict_of_subset hb hae)
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ht.congr' ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hs)] with n hn
  have hsub : euclideanBall x ((n : ℝ) + 1)⁻¹ ⊆ U :=
    (euclideanBall_subset_euclideanBall (by positivity) hn).trans hb
  simp only [Set.inter_eq_right.2 hsub, volumeAverage, shrinkingBallAverage, setAverage_eq,
    smul_eq_mul, Measure.real]

private theorem measurable_increment_value {Ω : Type*} [MeasurableSpace Ω]
    {U : Set (Vec d)} (hU : IsOpen U) (u v : Ω → Vec d → ℝ)
    (hv : ∀ ω, ContinuousOn (v ω) U ∧ v ω =ᵐ[volume.restrict U] u ω)
    (hA : ∀ {B : Set (Vec d)}, MeasurableSet B → B ⊆ U →
      Measurable (fun ω ↦ volumeAverage B (u ω)))
    (x : Vec d) (hx : x ∈ U) : Measurable (fun ω ↦ v ω x) := by
  let B (n : ℕ) := U ∩ euclideanBall x ((n : ℝ) + 1)⁻¹
  let A (n : ℕ) (ω : Ω) := volumeAverage (B n) (u ω)
  have hm (n : ℕ) : Measurable (A n) := by
    have hb : MeasurableSet (B n) :=
      hU.measurableSet.inter (isOpen_euclideanBall _ _).measurableSet
    exact hA (B := B n) hb Set.inter_subset_left
  have ht (ω : Ω) : Tendsto (fun n ↦ A n ω) atTop (𝓝 (v ω x)) :=
    tendsto_increment_averages hU (u := u ω) (v := v ω) (hv ω).1 (hv ω).2 hx
  exact measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 ht)

private theorem measurable_increment_representative {Ω : Type*} [MeasurableSpace Ω]
    {U : Set (Vec d)} (hU : IsOpen U) (u v : Ω → Vec d → ℝ)
    (hv : ∀ ω, ContinuousOn (v ω) U ∧ v ω =ᵐ[volume.restrict U] u ω)
    (hA : ∀ {B : Set (Vec d)}, MeasurableSet B → B ⊆ U →
      Measurable (fun ω ↦ volumeAverage B (u ω))) :
    Measurable (fun t : Ω × U ↦ v t.1 t.2.1) := by
  have h : Measurable (fun t : U × Ω ↦ v t.2 t.1.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun x : U ↦ fun ω ↦ v ω x.1)
      (fun ω ↦ (hv ω).1.domRestrict)
      (fun x ↦ measurable_increment_value hU u v hv (fun hB hBU ↦ hA hB hBU) x.1 x.2)
  exact h.comp measurable_swap

theorem measurable_harmonicCubeFun_representative {Ω : Type*} [MeasurableSpace Ω]
    (M : ABKModel d) (m : ℤ) (W : Ω → ℤ → ShellField d) (ξ : Ω → Vec d)
    (hξ : Measurable ξ)
    (hW : ∀ x : Vec d, Measurable fun ω ↦ coeffField M.nu m (W ω) x) :
    Measurable (fun t : Ω × {x : Vec d // x ∈ cube 0 m} ↦
      shrinkingAverageLimit (harmonicCubeFun M 0 m (W t.1) (ξ t.1)) t.2.1) := by
  let := neZero_of_model M
  let U := cube (0 : Vec d) m
  let hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain 0 m).1, (Model.cube_isDomain 0 m).2.1⟩
  let u (ω : Ω) := harmonicCubeFun M 0 m (W ω) (ξ ω)
  let a (ω : Ω) := (coeffField M.nu m (W ω) : CoeffField d)
  let w (ω : Ω) := solutionZeroTrace U hU (a ω)
    (coeffField_isUniformlyElliptic M.nu_pos m (W ω) hU.2) (ξ ω) 0
  have hc (ω : Ω) := (Model.shell_series_ae M).2 (W ω) m
  have hw : StronglyMeasurable w := Model.stronglyMeasurable_solutionZeroTrace_continuous
    M.nu_pos hU a (fun ω ↦ (hc ω).1) (fun ω ↦ (hc ω).2)
    (fun x _ ↦ hW x) (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos m (W ω) hU.2) ξ hξ
  have hA {B : Set (Vec d)} (hB : MeasurableSet B) (hBU : B ⊆ U) :
      Measurable (fun ω ↦ volumeAverage B (u ω)) := by
    change Measurable (fun ω ↦ volumeAverage B
      (fun y ↦ vecDot (ξ ω) y + ZeroTraceSobolev.toL2 (w ω) y))
    exact measurable_solution_average m ξ hξ w hw hB hBU
  exact measurable_increment_representative hU.1 u (fun ω ↦ shrinkingAverageLimit (u ω))
    (fun ω ↦ harmonicCubeFun_continuousRepresentative M 0 m (W ω) (ξ ω)) (fun hB hBU ↦ hA hB hBU)

end AZCondensed.Increments
