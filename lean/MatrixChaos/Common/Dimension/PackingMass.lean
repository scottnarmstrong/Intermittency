module

public import MatrixChaos.Frozen.Defs.upperBoxDim
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import MatrixChaos.Common.Dimension.Box
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Instances.ENNReal.ENatENNReal

/-! # Packing estimates from a uniform lower bound on ball masses -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private theorem coveringNumber_le_of_le_ballMass {μ : Measure X} {G : Set X}
    (r : ℝ≥0) {m : ℝ≥0∞} (hm : 0 < m) (hm' : m ≠ ⊤)
    (hball : ∀ x ∈ G, m ≤ μ (Metric.ball x ((r : ℝ) / 2))) :
    (Metric.coveringNumber r G : ℝ≥0∞) ≤ μ univ / m := by
  refine (ENat.toENNReal_mono (Metric.coveringNumber_le_packingNumber r G)).trans ?_
  unfold Metric.packingNumber
  simp_rw [ENat.toENNReal_mono.map_iSup_of_continuousAt
    ENat.continuous_toENNReal.continuousAt (by simpa only [bot_eq_zero] using ENat.toENNReal_zero), iSup_le_iff]
  intro A hAG hsep
  apply (ENNReal.le_div_iff_mul_le (.inl hm.ne') (.inl hm')).2
  rw [← ENat.card_coe_set_eq, ← ENNReal.tsum_const]
  refine (ENNReal.tsum_le_tsum (fun x : A => hball x (hAG x.property))).trans ?_
  refine (tsum_meas_le_meas_iUnion_of_disjoint μ (fun _ => measurableSet_ball) ?_).trans
    (measure_mono (subset_univ _))
  intro x y hxy
  apply Metric.ball_disjoint_ball
  rw [← add_div, add_self_div_two]
  have hxy' : (r : ℝ≥0∞) < edist (x : X) (y : X) := hsep x.property y.property (fun h => hxy (Subtype.ext h))
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hxy'
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg).1 hxy' |>.le

/-- A uniform lower power bound on small ball masses bounds the upper box dimension. -/
theorem upperBoxDim_le_of_rpow_le_ballMass {μ : Measure X} [IsFiniteMeasure μ] {G : Set X}
    {s : ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ∀ x ∈ G, ∀ r ∈ Ioo 0 ρ, (ENNReal.ofReal r) ^ s ≤ μ (Metric.ball x r)) :
    upperBoxDim G ≤ (s : EReal) := by
  have hC : μ univ * (2 : ℝ≥0∞) ^ s ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top μ _) (ENNReal.rpow_ne_top_of_ne_zero (by norm_num)
      (by norm_num))
  refine upperBoxDim_le_of_eventually_coveringNumber_le hC ?_
  have hnear : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r ∈ Ioo (0 : ℝ≥0) ⟨ρ, hρ.le⟩ :=
    (nhdsGT_basis _).mem_of_mem hρ
  filter_upwards [hnear] with r hr
  have hr' : 0 < (r : ℝ) / 2 := half_pos hr.1
  have hpos : 0 < (ENNReal.ofReal ((r : ℝ) / 2)) ^ s :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr') ENNReal.ofReal_ne_top
  refine (coveringNumber_le_of_le_ballMass r hpos
    (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_ne_zero_iff.2 hr') ENNReal.ofReal_ne_top)
    (fun x hx => hball x hx ((r : ℝ) / 2) ⟨hr', (half_lt_self hr.1).trans hr.2⟩)).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat,
    div_eq_mul_inv, ← ENNReal.rpow_neg, div_eq_mul_inv (r : ℝ≥0∞) 2,
    ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top (by simp),
    ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg, mul_comm ((r : ℝ≥0∞) ^ (-s)), ← mul_assoc]

end MatrixChaos
