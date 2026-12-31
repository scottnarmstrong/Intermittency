module

public import Homogenization.Sobolev.Foundations.CoerciveH1
public import Homogenization.Sobolev.L2Ambient
import Algsuperdiff.Section5.Support.SolutionSelector
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Order.LiminfLimsup

/-! # Jointly measurable versions of continuous local potentials -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

private noncomputable def reinsertion_ball_readout {d : ℕ} {U : Set (Vec d)}
    (r : ℝ) (p : ScalarL2 U × Vec d) : ℝ :=
  (volume.real (Metric.ball p.2 r))⁻¹ *
    ∫ x in Metric.ball p.2 r, p.1 x ∂volumeMeasureOn U

private theorem reinsertion_measurable_ball_average {d : ℕ} {U : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] (r : ℝ) :
    @Measurable (ScalarL2 U × Vec d) ℝ ((borel (ScalarL2 U)).prod inferInstance) _
      (reinsertion_ball_readout (U := U) r) := by
  let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
  let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let η := volumeMeasureOn U
  let B : Set (Vec d × Vec d) := {p | dist p.2 p.1 < r}
  have hB : MeasurableSet B :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have hbx (x : Vec d) : (Prod.mk x) ⁻¹' B = Metric.ball x r := rfl
  have hv : Measurable (fun x : Vec d => volume.real (Metric.ball x r)) := by
    have H := measurable_measure_prodMk_left (ν := (volume : Measure (Vec d))) hB
    simpa only [measureReal_def, hbx] using H.ennreal_toReal
  have hI : Measurable (fun p : ScalarL2 U × Vec d => ∫ x in Metric.ball p.2 r, p.1 x ∂η) := by
    apply measurable_uncurry_of_continuous_of_measurable
      (u := fun (f : ScalarL2 U) (x : Vec d) => ∫ y in Metric.ball x r, f y ∂η)
    · intro x
      have hball : η (Metric.ball x r) ≠ ∞ := measure_ne_top η _
      simp_rw [← L2.inner_indicatorConstLp_one measurableSet_ball hball]
      exact continuous_const.inner continuous_id
    · intro f
      have hmeas : Measurable (B.indicator (fun p : Vec d × Vec d => f p.2)) :=
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).indicator hB
      have H := (hmeas.stronglyMeasurable.integral_prod_right' (ν := η)).measurable
      have he (x : Vec d) : (fun y => B.indicator (fun p : Vec d × Vec d => f p.2) (x, y)) =
          (Metric.ball x r).indicator f := by
        funext y
        by_cases hy : y ∈ Metric.ball x r
        · have hb : (x, y) ∈ B := hy
          rw [Set.indicator_of_mem hb, Set.indicator_of_mem hy]
        · have hb : (x, y) ∉ B := hy
          rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hy]
      simpa only [he, integral_indicator measurableSet_ball] using H
  exact ((hv.comp measurable_snd).inv).mul hI

private theorem reinsertion_ball_readout_tendsto {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) {f : ScalarL2 U} {g : Vec d → ℝ} (hg : ContinuousOn g U)
    (he : (f : Vec d → ℝ) =ᵐ[volumeMeasureOn U] g) {x : Vec d} (hx : x ∈ U) :
    Tendsto (fun n : ℕ => reinsertion_ball_readout (1 / ((n : ℝ) + 1)) (f, x)) atTop (𝓝 (g x)) := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  refine (Algsuperdiff.Section5.Support.tendsto_setAverage_ball_of_continuousOn hU hg hx
    (fun n => by dsimp only [r]; positivity) hr).congr' ?_
  filter_upwards [hr.eventually (gt_mem_nhds hε)] with n hn
  have hs : Metric.ball x (r n) ⊆ U := (Metric.ball_subset_ball hn.le).trans hsub
  change _ = reinsertion_ball_readout (r n) (f, x)
  rw [setAverage_eq, smul_eq_mul, reinsertion_ball_readout]
  change _ = (volume.real (Metric.ball x (r n)))⁻¹ *
    ∫ y in Metric.ball x (r n), f y ∂volume.restrict U
  rw [Measure.restrict_restrict measurableSet_ball, Set.inter_eq_left.mpr hs]
  congr 1
  exact integral_congr_ae (he.symm.filter_mono (ae_mono (Measure.restrict_mono_set volume hs)))

/-- Average a measurable scalar L² class on shrinking balls. On the event
where the Sobolev potential is continuous, the jointly measurable version
agrees at every point of the open observation set. -/
theorem exists_reinsertion_measurable_potential_version {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) [IsFiniteMeasure (volumeMeasureOn U)]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (u : Ω → H1Function U)
    (hu : @AEMeasurable _ _ (borel _) _ (fun ω => (u ω).toScalarL2) μ)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (u ω).toFun U) :
    ∃ f : Ω → Vec d → ℝ, Measurable (Function.uncurry f) ∧
      ∀ᵐ ω ∂μ, Set.EqOn (f ω) (u ω).toFun U := by
  let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
  let v := hu.mk (fun ω => (u ω).toScalarL2)
  have hv : Measurable v := hu.measurable_mk
  let G (p : Ω × Vec d) : ScalarL2 U × Vec d := (v p.1, p.2)
  have hG : Measurable G := (hv.comp measurable_fst).prodMk measurable_snd
  let A (n : ℕ) := reinsertion_ball_readout (1 / ((n : ℝ) + 1)) ∘ G
  have hA (n : ℕ) : Measurable (A n) :=
    (reinsertion_measurable_ball_average (1 / ((n : ℝ) + 1))).comp hG
  refine ⟨fun ω x => limsup (fun n => A n (ω, x)) atTop, Measurable.limsup hA, ?_⟩
  filter_upwards [hu.ae_eq_mk, hc] with ω hw hω
  intro x hx
  have he : (v ω : Vec d → ℝ) =ᵐ[volumeMeasureOn U] (u ω).toFun := by
    change (u ω).toScalarL2 = v ω at hw
    rw [← hw]
    exact (u ω).coeFn_toScalarL2
  exact (reinsertion_ball_readout_tendsto hU hω he hx).limsup_eq

end SpontaneousStochasticity.Reinsert
