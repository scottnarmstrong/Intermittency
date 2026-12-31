module

public import MatrixChaos.Frozen.Defs.hausdorffDim
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import MatrixChaos.Common.Dimension.Box
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup

/-! # Hausdorff dimension is bounded by the lower box dimension -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*} [EMetricSpace X]

private theorem hausdorffMeasure_eq_zero_of_frequently_coveringNumber_le
    [MeasurableSpace X] [BorelSpace X] {G : Set X}
    {s t : ℝ} (ht : 0 ≤ t) (hst : s < t)
    (h : ∃ᶠ r : ℝ≥0 in 𝓝[>] 0,
      (Metric.coveringNumber r G : ℝ≥0∞) ≤ (r : ℝ≥0∞) ^ (-s)) :
    μH[t] G = 0 := by
  let l := 𝓝[>] (0 : ℝ≥0) ⊓ 𝓟 {r | (Metric.coveringNumber r G : ℝ≥0∞) ≤ (r : ℝ≥0∞) ^ (-s)}
  have : l.NeBot := frequently_iff_neBot.1 h
  have hc : ∀ᶠ r in l, (Metric.coveringNumber r G : ℝ≥0∞) ≤ (r : ℝ≥0∞) ^ (-s) :=
    le_principal_iff.1 inf_le_right
  have hr : ∀ᶠ r in l, 0 < r := Filter.Eventually.filter_mono inf_le_left
    (self_mem_nhdsWithin : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r ∈ Ioi 0)
  have hfinite : ∀ᶠ r in l, coveringNumber r G ≠ ⊤ := by
    filter_upwards [hc, hr] with r hc hr
    exact ENat.toENNReal_ne_top.1 (ne_top_of_le_ne_top
      (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.coe_ne_zero.2 hr.ne') ENNReal.coe_ne_top) hc)
  let V (r : ℝ≥0) (x : minimalCover r G) : Set X := closedEBall (x : X) r
  have hdiam (r : ℝ≥0) (x : minimalCover r G) : ediam (V r x) ≤ 2 * r := ediam_closedEBall_le
  have hcoe : Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞)) l (𝓝 0) := by
    have hc₀ : Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞)) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.coe_zero] using ENNReal.continuous_coe.tendsto (0 : ℝ≥0)
    exact hc₀.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
  have hscale : Tendsto (fun r : ℝ≥0 => 2 * (r : ℝ≥0∞)) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hcoe (Or.inr (by norm_num))
  have (r : ℝ≥0) : Countable (minimalCover r G) := (finite_minimalCover (ε := r) (A := G)).countable
  have hHaus := Measure.hausdorffMeasure_le_liminf_tsum t G _ hscale V
    (Eventually.of_forall hdiam) (hfinite.mono fun r hr =>
      by simpa only [V, iUnion_subtype] using
        isCover_iff_subset_iUnion_closedEBall.1 (isCover_minimalCover hr))
  have hlimit : Tendsto (fun r : ℝ≥0 => (2 : ℝ≥0∞) ^ t * (r : ℝ≥0∞) ^ (t - s)) l (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
      (ENNReal.rpow_ne_top_of_nonneg ht (by norm_num)) (sub_pos.2 hst)).comp hcoe
  refine nonpos_iff_eq_zero.1 (hHaus.trans ?_)
  rw [← hlimit.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hc, hr, hfinite] with r hc hr hfinite
  calc
    (∑' x : minimalCover r G, ediam (V r x) ^ t) ≤
        ∑' _ : minimalCover r G, (2 * (r : ℝ≥0∞)) ^ t :=
      ENNReal.tsum_le_tsum fun x => ENNReal.rpow_le_rpow (hdiam r x) ht
    _ ≤ (r : ℝ≥0∞) ^ (-s) * (2 * (r : ℝ≥0∞)) ^ t := by
      rw [ENNReal.tsum_const, ENat.card_coe_set_eq, encard_minimalCover hfinite]
      gcongr
    _ = (2 : ℝ≥0∞) ^ t * (r : ℝ≥0∞) ^ (t - s) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ht, mul_left_comm, ← ENNReal.rpow_add _ _
        (ENNReal.coe_ne_zero.2 hr.ne') ENNReal.coe_ne_top, show -s + t = t - s by ring]

/-- Hausdorff dimension is at most the lower limit of the box-counting quotient. -/
theorem hausdorffDim_le_lowerBoxDim (G : Set X) :
    hausdorffDim G ≤
      liminf (fun r : ℝ≥0 =>
        ENNReal.log (Metric.coveringNumber r G : ℝ≥0∞) / (Real.log (r⁻¹ : ℝ) : EReal))
        (𝓝[>] 0) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  by_contra! h
  obtain ⟨s, hs, hsG⟩ := EReal.exists_between_coe_real h
  obtain ⟨t, hst, htG⟩ := EReal.exists_between_coe_real hsG
  have hnear : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r ∈ Ioo (0 : ℝ≥0) 1 :=
    (nhdsGT_basis _).mem_of_mem zero_lt_one
  have hfreq : ∃ᶠ r : ℝ≥0 in 𝓝[>] 0,
      (Metric.coveringNumber r G : ℝ≥0∞) ≤ (r : ℝ≥0∞) ^ (-s) :=
    ((frequently_lt_of_liminf_lt (h := hs)).and_eventually hnear).mono fun r hr =>
      (coveringNumber_logRatio_le_iff hr.2.1 hr.2.2 s).1 hr.1.le
  have hzero := hausdorffMeasure_eq_zero_of_frequently_coveringNumber_le
    (le_max_right t 0) ((EReal.coe_lt_coe_iff.1 hst).trans_le (le_max_left t 0)) hfreq
  have hG : G.Nonempty := by
    contrapose! htG
    simp [htG, hausdorffDim]
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht] at hzero
    have hcast : ((ENNReal.ofReal t : ℝ≥0∞) : EReal) = (t : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left ht]
    rw [hausdorffDim, ite_eq_right hG.ne_empty, ← hcast, EReal.coe_ennreal_lt_coe_ennreal_iff] at htG
    let d : ℝ≥0 := ⟨t, ht⟩
    have hd : (d : ℝ≥0∞) < dimH G := by
      rwa [← ENNReal.ofReal_coe_nnreal]
    have hinfty : μH[(d : ℝ)] G = ⊤ := hausdorffMeasure_of_lt_dimH hd
    change μH[(d : ℝ)] G = 0 at hzero
    rw [hinfty] at hzero
    exact ENNReal.top_ne_zero hzero
  · rw [max_eq_right (le_of_not_ge ht)] at hzero
    exact (not_le_of_gt (zero_lt_one : (0 : ℝ≥0∞) < 1))
      (hzero ▸ Measure.one_le_hausdorffMeasure_zero_of_nonempty hG)

end MatrixChaos
