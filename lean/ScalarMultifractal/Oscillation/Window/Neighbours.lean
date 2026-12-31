module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import ScalarMultifractal.Oscillation.Window.Geometry
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Dimension.Cells
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ScalarMultifractal.Cells.Cover

/-!
# The oscillation of `U_*` and of the cells which meet it

`sections/06-pressure.tex:121` (proof of Proposition 6.5(a), Step 3): `M(U_*; u) ≤ ∑ 3^{m'} osc_{I'} u`, the sum over
the at most `2^d` cells `I'` of scale `-m'` which meet `U_*`. Here `osc_{I'} u` is the diameter of `u(I')`. The paper
joins the cells through their faces. We use instead that the image of a segment is an interval, covered by the
closures of the sets `u(I')`, so its length is at most the sum of their diameters.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_le_of_sq_le)
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Window

variable {d : ℕ}

/-- The oscillation of a continuous function on a cube of scale `s` is at most the sum of its oscillations on the
cells of scale `s` which meet the cube. -/
theorem ediam_image_cube_le {x₀ : Vec d} {s : ℤ} {u : Vec d → ℝ} (hu : ContinuousOn u (cube x₀ s)) :
    Metric.ediam (u '' cube x₀ s) ≤ ∑ v ∈ (finite_neighbours x₀ s).1.toFinset,
      Metric.ediam (u '' cube (latticePt s v) s) := by
  have hopen : IsOpen (cube x₀ s) := (cube_isDomain x₀ s).1
  have hconv : Convex ℝ (cube x₀ s) := by
    rw [IntermittentField.Dimension.cube_eq_ball]
    exact convex_ball _ _
  refine Metric.ediam_image_le_iff.2 fun a ha b hb ↦ ?_
  have hseg := hconv.segment_subset ha hb
  have hcov : u '' segment ℝ a b ⊆ ⋃ v ∈ (finite_neighbours x₀ s).1.toFinset,
      closure (u '' cube (latticePt s v) s) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxU := hseg hx
    have hxc := Cells.mem_closure_cube_cellOf s x
    have hxc' : x ∈ closure (cube (latticePt s (IntermittentField.cellOf s x)) s ∩ cube x₀ s) :=
      hopen.closure_inter ⟨hxc, hxU⟩
    refine Set.mem_biUnion (x := IntermittentField.cellOf s x) ?_ ?_
    · exact (Set.Finite.mem_toFinset _).2 (closure_nonempty_iff.1 ⟨x, hxc'⟩)
    · exact closure_mono (Set.image_mono Set.inter_subset_left)
        (((hu.continuousAt (hopen.mem_nhds hxU)).continuousWithinAt).mem_closure_image hxc')
  have hint : Set.uIcc (u a) (u b) ⊆ u '' segment ℝ a b :=
    (((convex_segment a b).isPreconnected.image u (hu.mono hseg)).ordConnected).uIcc_subset
      ⟨a, left_mem_segment ℝ a b, rfl⟩ ⟨b, right_mem_segment ℝ a b, rfl⟩
  calc edist (u a) (u b) = volume (Set.uIcc (u a) (u b)) := by
        rw [Real.volume_interval, edist_comm, edist_dist, Real.dist_eq]
    _ ≤ ∑ v ∈ (finite_neighbours x₀ s).1.toFinset, volume (closure (u '' cube (latticePt s v) s)) :=
        (measure_mono (hint.trans hcov)).trans (measure_biUnion_finset_le _ _)
    _ ≤ _ := Finset.sum_le_sum fun v _ ↦ (Real.volume_le_diam _).trans_eq (Metric.ediam_closure _)

/-- `M(U; u) ≤ 3^{-s} osc_U u` for a cube `U` of scale `s` and a function continuous on `U`. -/
theorem ofReal_cubeOscillation_le_ediam (x₀ : Vec d) (s : ℤ) {u : Vec d → ℝ} (hu : ContinuousOn u (cube x₀ s)) :
    ENNReal.ofReal (cubeOscillation (cube x₀ s) s u) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-s)) * Metric.ediam (u '' cube x₀ s) := by
  have hdom := cube_isDomain x₀ s
  have h3 : (0 : ℝ) < 3 ^ (-s) := by positivity
  by_cases hD : Metric.ediam (u '' cube x₀ s) = ⊤
  · rw [hD, ENNReal.mul_top (by simpa using h3)]
    exact le_top
  set B := (Metric.ediam (u '' cube x₀ s)).toReal with hB
  have hosc : ∀ a ∈ cube x₀ s, ∀ b ∈ cube x₀ s, |u a - u b| ≤ B := fun a ha b hb ↦ by
    rw [← Real.dist_eq, dist_edist]
    exact ENNReal.toReal_mono hD (Metric.edist_le_ediam_of_mem ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  rw [← ENNReal.ofReal_toReal hD, ← hB, ← ENNReal.ofReal_mul h3.le]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ h3.le)
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hms : MeasurableSet (cube x₀ s) := hdom.1.measurableSet
  have hfin : volume (cube x₀ s) ≠ ⊤ := hdom.2.1.measure_lt_top.ne
  have hvol : 0 < (volume (cube x₀ s)).toReal :=
    ENNReal.toReal_pos (hdom.1.measure_pos volume hdom.2.2).ne' hfin
  have : IsFiniteMeasure (volume.restrict (cube x₀ s)) := isFiniteMeasure_restrict.2 hfin
  -- an average of a function bounded by `R` is bounded by `R`
  have havg : ∀ (f : Vec d → ℝ) (R : ℝ), (∀ x ∈ cube x₀ s, |f x| ≤ R) → |volumeAverage (cube x₀ s) f| ≤ R :=
    fun f R hf ↦ by
      rw [volumeAverage, abs_mul, abs_inv, abs_of_pos hvol, inv_mul_le_iff₀ hvol, mul_comm]
      simpa only [Real.norm_eq_abs, measureReal_def] using
        norm_setIntegral_le_of_norm_le_const (μ := volume) hfin.lt_top (fun x hx ↦ (Real.norm_eq_abs (f x)).trans_le (hf x hx))
  obtain ⟨c, hc⟩ := hdom.2.2
  have hui : IntegrableOn u (cube x₀ s) := by
    refine Integrable.of_bound (hu.aestronglyMeasurable hms) (|u c| + B) ((ae_restrict_iff' hms).2 (ae_of_all _ fun x hx ↦ ?_))
    have h1 := abs_sub_abs_le_abs_sub (u x) (u c)
    rw [Real.norm_eq_abs]
    linarith only [h1, hosc x hx c hc]
  have hdev : ∀ x ∈ cube x₀ s, |u x - volumeAverage (cube x₀ s) u| ≤ B := fun x hx ↦ by
    have e : u x - volumeAverage (cube x₀ s) u = volumeAverage (cube x₀ s) fun y ↦ u x - u y := by
      rw [volumeAverage, volumeAverage, integral_sub (integrable_const _) hui, setIntegral_const, smul_eq_mul,
        mul_sub, measureReal_def, inv_mul_cancel_left₀ hvol.ne']
    rw [e]
    exact havg _ _ fun y hy ↦ hosc x hx y hy
  refine normalizedL2On_le_of_sq_le hB0 ((le_abs_self _).trans (havg _ _ fun x hx ↦ ?_))
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hdev x hx) 2

/-- **`M(U_*; u) ≤ ∑ 3^{m'} osc_{I'} u`**, the sum over the (at most `2^d`, `finite_neighbours`) cells `I'` of the scale
`s = -m'` of `U_*` which meet it. -/
theorem ofReal_cubeOscillation_le_sum (x₀ : Vec d) (s : ℤ) {u : Vec d → ℝ} (hu : ContinuousOn u (cube x₀ s)) :
    ENNReal.ofReal (cubeOscillation (cube x₀ s) s u) ≤ ∑ v ∈ (finite_neighbours x₀ s).1.toFinset,
      ENNReal.ofReal ((3 : ℝ) ^ (-s)) * Metric.ediam (u '' cube (latticePt s v) s) := by
  rw [← Finset.mul_sum]
  exact (ofReal_cubeOscillation_le_ediam x₀ s hu).trans (mul_le_mul' le_rfl (ediam_image_cube_le hu))

end ScalarMultifractal.Oscillation.Window
