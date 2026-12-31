module

public import AnomalousScaling.Prelim.Defs.Size
public import Homogenization.Sobolev.L2Ambient
import AnomalousScaling.TwoLevel.Window.Oscillation
import AnomalousScaling.TwoLevel.Defs.Box
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy


/-!
# Measurability of clipped-cube oscillations

The oscillation is continuous in the scalar `L²` class at each fixed window,
and measurable in the centre at each fixed scalar `L²` class.
-/

public section

open MeasureTheory Homogenization Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace AnomalousScaling.Block

private theorem blk_continuous_clipped_variance {d : ℕ} {V W : Set (Vec d)}
    (hW : MeasurableSet W) (hWV : W ⊆ V) (hWfin : volume W ≠ ∞) :
    Continuous (fun f : ScalarL2 V ↦ volumeAverage W f) ∧
      Continuous (fun f : ScalarL2 V ↦ volumeAverage W (fun z ↦ f z ^ 2)) := by
  let μ : Measure (Vec d) := volume.restrict V
  have hμ : μ.restrict W = volume.restrict W :=
    Measure.restrict_restrict_of_subset hWV
  have hμW : μ W ≠ ∞ :=
    ne_top_of_le_ne_top hWfin (Measure.restrict_apply_le _ _)
  let a : ScalarL2 V := indicatorConstLp 2 hW hμW 1
  have hmean (f : ScalarL2 V) :
      volumeAverage W f = (volume W).toReal⁻¹ * inner ℝ a f := by
    unfold volumeAverage
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ f hW 1 hμW, hμ]
    simp
  let e := LpToLpRestrictCLM (Vec d) ℝ ℝ μ 2 W
  have hvar (f : ScalarL2 V) :
      volumeAverage W (fun z ↦ f z ^ 2) = (volume W).toReal⁻¹ * ‖e f‖ ^ 2 := by
    have hh := LpToLpRestrictCLM_coeFn ℝ W f
    unfold volumeAverage
    rw [Lp.norm_def]
    have hn : eLpNorm (e f) 2 (μ.restrict W) = eLpNorm f 2 (μ.restrict W) :=
      eLpNorm_congr_ae hh
    rw [hn, hμ, toReal_eLpNorm_two_sq_eq_integral_sq]
    exact (Lp.memLp f).mono_measure (Measure.restrict_mono hWV le_rfl)
  constructor
  · simp_rw [hmean]
    exact continuous_const.mul (continuous_const.inner continuous_id)
  · simp_rw [hvar]
    exact continuous_const.mul (e.continuous.norm.pow 2)

private theorem blk_clipped_oscillation_formula {d : ℕ} (x : Vec d) (m l : ℤ)
    (u : ScalarL2 (cube x m)) (y : cube x m) :
    let W := cube y.val l ∩ cube x m
    cubeOscillation W (min l m) u = (3 : ℝ) ^ (-(min l m)) *
      Real.sqrt (volumeAverage W (fun z ↦ u z ^ 2) - volumeAverage W u ^ 2) := by
  intro W
  have hbox := AnomalousScaling.TwoLevel.isBox_cube_inter y.property l
  have hfinite : volume W ≠ ∞ := hbox.isBounded.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hfinite
  have hmem : MemLp u 2 (volume.restrict W) :=
    (Lp.memLp u).mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  rw [cubeOscillation, normalizedL2On,
    volumeAverage_sub_const_sq hbox.measurableSet hbox.volume_toReal_pos hfinite
      (hmem.integrable one_le_two) hmem.integrable_sq]
  congr 2
  ring

private theorem blk_continuous_clipped_oscillation {d : ℕ} (x : Vec d) (m l : ℤ)
    (y : cube x m) :
    Continuous (fun u : ScalarL2 (cube x m) ↦
      cubeOscillation (cube y.val l ∩ cube x m) (min l m) u) := by
  let W := cube y.val l ∩ cube x m
  have hbox := AnomalousScaling.TwoLevel.isBox_cube_inter y.property l
  obtain ⟨hmean, hvar⟩ := blk_continuous_clipped_variance (V := cube x m) (W := W)
    hbox.measurableSet Set.inter_subset_right hbox.isBounded.measure_lt_top.ne
  simp_rw [blk_clipped_oscillation_formula]
  exact continuous_const.mul (hvar.sub (hmean.pow 2)).sqrt

private theorem blk_stronglyMeasurable_parameter {Ω Y E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [TopologicalSpace E] {f : Ω → E} (hf : StronglyMeasurable f)
    {F : E → Y → ℝ} (hc : ∀ y, Continuous (fun u ↦ F u y)) (hm : ∀ u, Measurable (F u)) :
    StronglyMeasurable (fun p : Y × Ω ↦ F (f p.2) p.1) := by
  let G (n : ℕ) (p : Y × Ω) := F (hf.approx n p.2) p.1
  refine stronglyMeasurable_of_tendsto atTop (f := G) (fun n ↦ ?_) ?_
  · let S := (hf.approx n).range
    let : MeasurableSpace E := ⊤
    let : MeasurableSingletonClass E := ⟨fun _ ↦ trivial⟩
    have hS : Measurable (fun p : Y × S ↦ F p.2.val p.1) :=
      measurable_from_prod_countable_left (fun u : S ↦ hm u.val)
    let T (p : Y × Ω) : Y × S := (p.1, ⟨hf.approx n p.2, SimpleFunc.mem_range_self _ _⟩)
    have hT : Measurable T := measurable_fst.prodMk
      (((hf.approx n).measurable.comp measurable_snd).subtype_mk)
    exact (hS.comp hT).stronglyMeasurable
  · rw [tendsto_pi_nhds]
    exact fun p ↦ ((hc p.1).tendsto (f p.2)).comp (hf.tendsto_approx p.2)

/-- Joint measurability of the oscillation of an L² family on the clipped
windows with centres inside the outer cube. -/
theorem blk_stronglyMeasurable_clipped_oscillation {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (x : Vec d) (m l : ℤ) {f : Ω → ScalarL2 (cube x m)} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun p : (cube x m) × Ω ↦
      cubeOscillation (cube p.1.val l ∩ cube x m) (min l m) (f p.2) := by
  let V := cube x m
  let F (u : ScalarL2 V) (y : V) := cubeOscillation (cube y.val l ∩ V) (min l m) u
  change StronglyMeasurable (fun p : V × Ω ↦ F (f p.2) p.1)
  refine blk_stronglyMeasurable_parameter hf (blk_continuous_clipped_oscillation x m l) ?_
  intro u
  exact (AnomalousScaling.TwoLevel.measurable_cubeOscillation_cube_inter x m l (min l m)
    (Lp.memLp u).aestronglyMeasurable).comp measurable_subtype_coe

end AnomalousScaling.Block
