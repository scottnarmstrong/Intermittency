module

public import SpontaneousStochasticity.PathModulus.Hitting
public import Algsuperdiff.Section5.Support.VecGauge
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # A positive probability of staying near the starting point -/

public section

namespace SpontaneousStochasticity.PathModulus

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open Filter MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal Topology

theorem pathStaysIn_measurableSet {d : ℕ} (u : ℝ≥0) {U : Set (Vec d)} (hU : IsOpen U) :
    MeasurableSet ((ContinuousPath.hitsSetBy u Uᶜ)ᶜ : Set (ContinuousPath (Vec d))) :=
  (pathHitsSetBy_isClosed u hU.isClosed_compl).isOpen_compl.measurableSet

theorem mem_pathStaysIn_iff {d : ℕ} (u : ℝ≥0) (U : Set (Vec d)) (w : ContinuousPath (Vec d)) :
    w ∈ (ContinuousPath.hitsSetBy u Uᶜ)ᶜ ↔ ∀ s : ℝ≥0, s ≤ u → w s ∈ U := by
  constructor
  · intro hw s hs
    by_contra hn
    exact hw ⟨⟨s, hs⟩, hn⟩
  · intro hw ⟨s, hs⟩
    exact hs (hw s.1 s.2)

/-- The initial Hölder bound supplies the half-probability estimate at
`sections/08-limit.tex:250`. -/
theorem exists_pathStaysIn_half_of_holder {d : ℕ} (Q : PathLaw d) (y : Vec d)
    (hstart : Q.toMeasure {w : ContinuousPath (Vec d) | w 0 = y} = 1)
    {alpha : ℝ} (hα : 0 < alpha)
    (hHolder : ∀ᵐ w ∂Q.toMeasure, ∃ H : ℝ, ∀ s : ℝ≥0, s ≤ 1 →
      vecNorm (w s - w 0) ≤ H * (s : ℝ) ^ alpha) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
      let u := ((r / (2 * H)) ^ (1 / alpha)).toNNReal
      (1 / 2 : ℝ≥0∞) ≤ Q.toMeasure (ContinuousPath.hitsSetBy u (Metric.ball y r)ᶜ)ᶜ := by
  let G (n : ℕ) : Set (ContinuousPath (Vec d)) := {w | w 0 = y ∧
    ∀ s : ℝ≥0, s ≤ 1 → vecNorm (w s - w 0) ≤ ((n : ℝ) + 1) * (s : ℝ) ^ alpha}
  have hm : Monotone G := by
    intro n m hnm w hw
    refine ⟨hw.1, fun s hs => (hw.2 s hs).trans ?_⟩
    gcongr
  have hStartMeas : MeasurableSet {w : ContinuousPath (Vec d) | w 0 = y} :=
    (isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const).measurableSet
  have hFull : Q.toMeasure (⋃ n, G n) = 1 := by
    have hAe : (⋃ n, G n) ∈ ae Q.toMeasure := by
      filter_upwards [hHolder, (mem_ae_iff_prob_eq_one hStartMeas).mpr hstart] with w hw hw0
      obtain ⟨H, hH⟩ := hw
      obtain ⟨n, hn⟩ := exists_nat_ge H
      refine mem_iUnion.mpr ⟨n, hw0, fun s hs => (hH s hs).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (hn.trans (by linarith)) (Real.rpow_nonneg s.2 _)
    exact (mem_ae_iff_prob_eq_one₀ (NullMeasurableSet.of_null (mem_ae_iff.mp hAe)).of_compl).mp hAe
  have hlim := tendsto_measure_iUnion_atTop (μ := Q.toMeasure) hm
  rw [hFull] at hlim
  have hhalf : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_nhds hhalf)).exists
  dsimp [Function.comp_def] at hn
  let H := (n : ℝ) + 1
  have hH : 1 ≤ H := by dsimp [H]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨H, hH, ?_⟩
  intro r hr u
  have hrat : 0 < r / (2 * H) := div_pos hr.1 (by linarith only [hH])
  have huraw : 0 < (r / (2 * H)) ^ (1 / alpha) := Real.rpow_pos_of_pos hrat _
  have huval : (u : ℝ) = (r / (2 * H)) ^ (1 / alpha) := Real.coe_toNNReal _ huraw.le
  have hu : u ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    rw [huval, NNReal.coe_one]
    exact Real.rpow_le_one hrat.le ((div_le_iff₀ (by linarith only [hH])).mpr
      (by linarith only [hr.2, hH])) (one_div_nonneg.mpr hα.le)
  refine hn.le.trans (measure_mono fun w hw => ?_)
  rw [mem_pathStaysIn_iff]
  intro s hs
  have hdist : dist (w s) y ≤ H * (s : ℝ) ^ alpha := by
    rw [← (show w 0 = y from hw.1), dist_eq_norm]
    exact (ShellField.norm_vec_le_vecNorm _).trans (hw.2 s (hs.trans hu))
  show dist (w s) y < r
  calc
    _ ≤ H * (s : ℝ) ^ alpha := hdist
    _ ≤ H * (u : ℝ) ^ alpha := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow s.2 (NNReal.coe_le_coe.mpr hs) hα.le) (zero_le_one.trans hH)
    _ = r / 2 := by
      rw [huval, ← Real.rpow_mul hrat.le, one_div_mul_cancel hα.ne', Real.rpow_one]
      field_simp
    _ < _ := by linarith only [hr.1]

end SpontaneousStochasticity.PathModulus
