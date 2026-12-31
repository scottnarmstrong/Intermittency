module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.IsLUB

/-! # Local dimensions and power bounds for ball masses -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MatrixChaos

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private theorem ballMass_logRatio_le_iff {a : ℝ≥0∞} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (s : ℝ) :
    ENNReal.log a / (Real.log r : EReal) ≤ (s : EReal) ↔ (ENNReal.ofReal r) ^ s ≤ a := by
  have hn : (Real.log r : EReal) < 0 := EReal.coe_neg'.2 (Real.log_neg hr hr')
  rw [← ENNReal.log_le_log_iff, ENNReal.log_rpow, ENNReal.log_ofReal_of_pos hr]
  have h : ((s : EReal) * (Real.log r : EReal)) / (Real.log r : EReal) = s :=
    (EReal.div_eq_iff (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hn.ne).2 rfl
  nth_rw 1 [← h]
  exact (EReal.strictAnti_div_right_of_neg hn (EReal.coe_ne_bot _)).le_iff_ge

/-- A strict lower local dimension threshold gives an eventual upper power bound. -/
theorem eventually_ballMass_le_rpow [OpensMeasurableSpace X] {μ : Measure X} {x : X} {s : ℝ}
    (h : (s : EReal) < lowerLocalDim μ x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.ball x r) ≤ (ENNReal.ofReal r) ^ s := by
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 :=
    (nhdsGT_basis _).mem_of_mem zero_lt_one
  filter_upwards [eventually_lt_of_lt_liminf h, hnear] with r hr hnear
  exact le_of_not_gt fun hgt => hr.not_ge ((ballMass_logRatio_le_iff hnear.1 hnear.2 s).2 hgt.le)

/-- A strict upper local dimension threshold gives an eventual lower power bound. -/
theorem eventually_rpow_le_ballMass [OpensMeasurableSpace X] {μ : Measure X} {x : X} {s : ℝ}
    (h : upperLocalDim μ x < (s : EReal)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (ENNReal.ofReal r) ^ s ≤ μ (Metric.ball x r) := by
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 :=
    (nhdsGT_basis _).mem_of_mem zero_lt_one
  filter_upwards [eventually_lt_of_limsup_lt h, hnear] with r hr hnear
  exact (ballMass_logRatio_le_iff hnear.1 hnear.2 s).1 hr.le

private theorem isClosed_ballMass_le (μ : Measure X) (r : ℝ) (c : ℝ≥0∞) :
    IsClosed {x | μ (Metric.ball x r) ≤ c} := by
  rw [← isOpen_compl_iff]
  apply Metric.isOpen_iff.2
  intro x hx
  have hx' : c < μ (Metric.ball x r) := lt_of_not_ge hx
  obtain ⟨u, hum, hur, hu⟩ := exists_seq_strictMono_tendsto r
  have hUnion : (⋃ n, Metric.ball x (u n)) = Metric.ball x r := by
    refine subset_antisymm (iUnion_subset fun n => Metric.ball_subset_ball (hur n).le) ?_
    intro z hz
    obtain ⟨n, hn⟩ := (hu.eventually (eventually_gt_nhds (Metric.mem_ball.1 hz))).exists
    exact mem_iUnion.2 ⟨n, Metric.mem_ball.2 hn⟩
  rw [← hUnion, Monotone.measure_iUnion (fun _ _ h => Metric.ball_subset_ball (hum.monotone h))]
    at hx'
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hx'
  refine ⟨r - u n, sub_pos.2 (hur n), ?_⟩
  intro y hy
  have hsub : Metric.ball x (u n) ⊆ Metric.ball y r :=
    Metric.ball_subset_ball' (by rw [dist_comm]; linarith [Metric.mem_ball.1 hy])
  exact not_le.2 (hn.trans_le (measure_mono hsub))

/-- The uniform upper power bound on small open balls is a closed condition on the center. -/
theorem isClosed_ballMass_le_rpow (μ : Measure X) (s ρ : ℝ) :
    IsClosed {x | ∀ r ∈ Ioo 0 ρ, μ (Metric.ball x r) ≤ (ENNReal.ofReal r) ^ s} := by
  simpa only [ofPred_forall] using
    isClosed_iInter fun r : ℝ => isClosed_iInter fun _ : r ∈ Ioo 0 ρ =>
      isClosed_ballMass_le μ r ((ENNReal.ofReal r) ^ s)

/-- The uniform lower power bound on small open balls is a closed condition on the center. -/
theorem isClosed_rpow_le_ballMass (μ : Measure X) (s ρ : ℝ) :
    IsClosed {x | ∀ r ∈ Ioo 0 ρ, (ENNReal.ofReal r) ^ s ≤ μ (Metric.ball x r)} := by
  rw [← isOpen_compl_iff]
  apply Metric.isOpen_iff.2
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le, exists_prop] at hx
  obtain ⟨r, hr, hmass⟩ := hx
  have hcont : Continuous fun t : ℝ => (ENNReal.ofReal t) ^ s :=
    ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
  obtain ⟨u, _, hu, hut⟩ := exists_seq_strictMono_tendsto' hr.1
  obtain ⟨n, hn⟩ := ((hcont.continuousAt.tendsto.comp hut).eventually
    (eventually_gt_nhds hmass)).exists
  refine ⟨r - u n, sub_pos.2 (hu n).2, ?_⟩
  intro y hy hy'
  have hsub : Metric.ball y (u n) ⊆ Metric.ball x r :=
    Metric.ball_subset_ball' (by linarith [Metric.mem_ball.1 hy])
  exact hn.not_ge ((hy' (u n) ⟨(hu n).1, (hu n).2.trans hr.2⟩).trans (measure_mono hsub))

end MatrixChaos
