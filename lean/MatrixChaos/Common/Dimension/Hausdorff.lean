module

public import MatrixChaos.Frozen.Defs.hausdorffDim
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IsLUB

/-! # Hausdorff dimension and mass distribution -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatrixChaos

/-- Every nonempty set has nonnegative Hausdorff dimension. -/
theorem hausdorffDim_nonneg {X : Type*} [EMetricSpace X] {G : Set X} (hG : G.Nonempty) :
    0 ≤ hausdorffDim G := by
  rw [hausdorffDim, ite_eq_right hG.ne_empty]
  exact EReal.coe_ennreal_nonneg _

/-- Hausdorff dimension is monotone with the empty-set convention. -/
theorem hausdorffDim_mono {X : Type*} [EMetricSpace X] {G H : Set X} (h : G ⊆ H) :
    hausdorffDim G ≤ hausdorffDim H := by
  rcases G.eq_empty_or_nonempty with rfl | hG
  · simp [hausdorffDim]
  · simpa only [hausdorffDim, ite_eq_right hG.ne_empty, ite_eq_right (hG.mono h).ne_empty] using
      EReal.coe_ennreal_le_coe_ennreal_iff.2 (dimH_mono h)

/-- Hausdorff dimension is countably stable with the empty-set convention. -/
theorem hausdorffDim_iUnion {X : Type*} [EMetricSpace X] {ι : Type*} [Countable ι]
    (G : ι → Set X) : hausdorffDim (⋃ i, G i) = ⨆ i, hausdorffDim (G i) := by
  refine le_antisymm ?_ (iSup_le fun i => hausdorffDim_mono (subset_iUnion G i))
  rcases (⋃ i, G i).eq_empty_or_nonempty with h | h
  · simp [h, hausdorffDim]
  have hnonneg : 0 ≤ ⨆ i, hausdorffDim (G i) := by
    obtain ⟨x, hx⟩ := h
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (hausdorffDim_nonneg ⟨x, hi⟩).trans (le_iSup (fun i => hausdorffDim (G i)) i)
  rw [hausdorffDim, ite_eq_right h.ne_empty, dimH_iUnion]
  obtain ⟨a, ha⟩ := EReal.range_coe_ennreal ▸ (show (⨆ i, hausdorffDim (G i)) ∈ Ici 0 from hnonneg)
  rw [← ha, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine iSup_le fun i => ?_
  rcases (G i).eq_empty_or_nonempty with hi | hi
  · simp only [hi, dimH_empty, zero_le]
  · apply EReal.coe_ennreal_le_coe_ennreal_iff.1
    rw [ha]
    simpa only [hausdorffDim, ite_eq_right hi.ne_empty] using
      le_iSup (fun i => hausdorffDim (G i)) i

/-- A positive-measure Borel set with a uniform small-ball upper power bound has Hausdorff
dimension at least the power. -/
theorem le_hausdorffDim_of_ballMass_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {G : Set X} (hG : MeasurableSet G) (hpos : 0 < μ G)
    {s : ℝ} (hs : 0 ≤ s) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ x ∈ G, ∀ r ∈ Ioo 0 ρ, μ (Metric.ball x r) ≤ (ENNReal.ofReal r) ^ s) :
    (s : EReal) ≤ hausdorffDim G := by
  have hdom : μ.restrict G ≤ μH[s] := by
    refine Measure.le_hausdorffMeasure s _ (ENNReal.ofReal (ρ / 2))
      (ENNReal.ofReal_pos.2 (by positivity)) fun V hV => ?_
    have hfin : ediam V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
    have hdiam : (ediam V).toReal < ρ := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
      rw [ENNReal.toReal_ofReal (by positivity)] at hh
      linarith
    rw [Measure.restrict_apply' hG]
    rcases (V ∩ G).eq_empty_or_nonempty with hVG | ⟨x, hxV, hxG⟩
    · simp only [hVG, measure_empty, zero_le]
    obtain ⟨r, _, hr, hrt⟩ := exists_seq_strictAnti_tendsto' hdiam
    have hcont : Continuous fun t : ℝ => (ENNReal.ofReal t) ^ s :=
      ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
    have hle : μ (V ∩ G) ≤ (ENNReal.ofReal (ediam V).toReal) ^ s := by
      refine ge_of_tendsto' (hcont.continuousAt.tendsto.comp hrt) fun n => ?_
      refine (measure_mono ?_).trans (hball x hxG (r n) ⟨lt_of_le_of_lt ENNReal.toReal_nonneg
        (hr n).1, (hr n).2⟩)
      intro y hy
      refine Metric.mem_ball.2 (lt_of_le_of_lt ?_ (hr n).1)
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
        ENNReal.toReal_mono hfin (edist_le_ediam_of_mem hy.1 hxV)
    rwa [ENNReal.ofReal_toReal hfin] at hle
  have hleG := Measure.le_iff'.mp hdom G
  rw [Measure.restrict_apply_self] at hleG
  have hHaus : 0 < μH[s] G := hpos.trans_le hleG
  have hn : G.Nonempty := by
    by_contra! h
    simp only [h, measure_empty, lt_irrefl] at hpos
  let t : ℝ≥0 := ⟨s, hs⟩
  have ht : (t : ℝ≥0∞) ≤ dimH G := le_dimH_of_hausdorffMeasure_ne_zero hHaus.ne'
  rw [hausdorffDim, ite_eq_right hn.ne_empty]
  have hcast : ((t : ℝ≥0∞) : EReal) = (s : EReal) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change (ENNReal.ofReal s : EReal) = (s : EReal)
    rw [EReal.coe_ennreal_ofReal, max_eq_left hs]
  exact hcast ▸ EReal.coe_ennreal_le_coe_ennreal_iff.2 ht

end MatrixChaos
