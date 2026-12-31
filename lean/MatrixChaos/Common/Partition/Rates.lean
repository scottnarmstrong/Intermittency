module

public import MatrixChaos.Frozen.Defs.lowerPartitionRate
public import MatrixChaos.Frozen.Defs.upperPartitionRate
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.upperBoxDim
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.LowerBox
import MatrixChaos.Common.Partition.Scales
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Dimension bounds from a partition-sum estimate -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace MatrixChaos

private theorem triadic_power_mul (n : ℕ) (s t : ℝ) :
    (3 : ℝ≥0∞) ^ (-(n : ℝ) * s) * (3 : ℝ≥0∞) ^ (-(n : ℝ) * t) =
      (3 : ℝ≥0∞) ^ (-(n : ℝ) * (s + t)) := by
  rw [← ENNReal.rpow_add _ _ (by norm_num) (by simp), mul_add]

private theorem eventually_triadic_power_le {C : ℝ≥0∞} (hC : 0 < C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (3 : ℝ≥0∞) ^ (-(n : ℝ) * δ) ≤ C := by
  have h := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.rpow_lt_one_of_one_lt_of_neg (x := 3) (by norm_num) (neg_lt_zero.2 hδ))).eventually
      (eventually_lt_nhds hC)
  filter_upwards [h] with n hn
  rw [show -(n : ℝ) * δ = -δ * n by ring, ENNReal.rpow_mul, ENNReal.rpow_natCast]
  exact hn.le

private theorem eventually_triadic_coveringNumber_ge_of_lt_hausdorffDim
    {X : Type*} [EMetricSpace X] {G : Set X} {A : ℝ≥0} (hA : 0 < A) {s : ℝ}
    (hs : (s : EReal) < hausdorffDim G) :
    ∀ᶠ n : ℕ in atTop,
      (↑(A / 3 ^ n : ℝ≥0) : ℝ≥0∞) ^ (-s) ≤ (Metric.coveringNumber (A / 3 ^ n) G : ℝ≥0∞) := by
  have hnear : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r ∈ Ioo (0 : ℝ≥0) 1 :=
    (nhdsGT_basis _).mem_of_mem zero_lt_one
  have hdim := eventually_lt_of_lt_liminf (hs.trans_le (hausdorffDim_le_lowerBoxDim G))
  have hbound : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0,
      (r : ℝ≥0∞) ^ (-s) ≤ (Metric.coveringNumber r G : ℝ≥0∞) := by
    filter_upwards [hnear, hdim] with r hr hquot
    exact le_of_not_ge fun hc => hquot.not_ge ((coveringNumber_logRatio_le_iff hr.1 hr.2 s).2 hc)
  exact (tendsto_triadicRadius hA).eventually hbound

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X]
variable (μ : Measure X) {q : ℝ} (hq : q ≠ 0) (𝒬 : ℕ → Finset (Set X))
variable {start : ℕ} (hstart : 0 < start)
variable (h𝒬 : ∀ n, start ≤ n → (𝒬 n).Nonempty)
variable (hBorel : ∀ n, start ≤ n → ∀ Q ∈ 𝒬 n, MeasurableSet Q)
variable {G : Set X} {A : ℝ≥0} (hA : 0 < A) {C : ℝ≥0∞} (hC : 0 < C) (hC' : C ≠ ⊤)
variable {β : ℝ}
variable (h : ∀ᶠ n : ℕ in atTop,
  (Metric.coveringNumber (A / 3 ^ n) G : ℝ≥0∞) * (C * (3 : ℝ≥0∞) ^ (-(n : ℝ) * β)) ≤
    ∑ Q ∈ 𝒬 n, μ Q ^ q)

include hA hC hC' h in
/-- A lower partition rate bounds the upper box dimension of a set whose covering
numbers are controlled by the partition sums. -/
theorem upperBoxDim_le_sub_lowerPartitionRate :
    upperBoxDim G ≤ (β : EReal) - lowerPartitionRate μ q 𝒬 hq start hstart h𝒬 hBorel := by
  let L := lowerPartitionRate μ q 𝒬 hq start hstart h𝒬 hBorel
  by_contra! hlt
  obtain ⟨s, hs, hsG⟩ := EReal.exists_between_coe_real hlt
  change (β : EReal) - L < (s : EReal) at hs
  have hsL : (↑(β - s) : EReal) < L := by
    rw [EReal.coe_sub]
    apply (EReal.sub_lt_iff (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).2
    exact (add_comm (s : EReal) L) ▸
      (EReal.sub_lt_iff (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).1 hs
  have he := eventually_lt_of_lt_liminf (show (↑(β - s) : EReal) <
      liminf (fun n => partitionExponent μ q (𝒬 (n + start)) (n + start) (by omega)
        hq (h𝒬 _ (by omega)) (hBorel _ (by omega))) atTop from hsL)
  obtain ⟨K, hK⟩ := eventually_atTop.1 he
  have hCe : C⁻¹ * (A : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 hC.ne')
    (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.coe_ne_zero.2 hA.ne') ENNReal.coe_ne_top)
  apply hsG.not_ge
  apply upperBoxDim_le_of_eventually_triadic_coveringNumber_le hA hCe
  filter_upwards [h, eventually_ge_atTop (K + start)] with n hn hkn
  have hrate := hK (n - start) (show K ≤ n - start by omega)
  have hz := (le_partitionExponent_iff μ _ (by omega) hq
    (h𝒬 _ (by omega)) (hBorel _ (by omega)) (β - s)).1 hrate.le
  rw [Nat.sub_add_cancel (show start ≤ n by omega)] at hz
  let w := (3 : ℝ≥0∞) ^ (-(n : ℝ) * β)
  have hw0 : w ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by simp)).ne'
  have hwf : w ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by simp)
  have hc : (Metric.coveringNumber (A / 3 ^ n) G : ℝ≥0∞) ≤
      C⁻¹ * (3 : ℝ≥0∞) ^ (-(n : ℝ) * (-s)) := by
    apply (ENNReal.mul_le_mul_iff_left (mul_ne_zero hC.ne' hw0) (ENNReal.mul_ne_top hC' hwf)).1
    refine (hn.trans hz).trans_eq ?_
    symm
    rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel hC.ne' hC', one_mul]
    rw [mul_comm, triadic_power_mul, sub_eq_add_neg]
  refine hc.trans_eq ?_
  rw [triadicRadius_rpow, mul_assoc, ← mul_assoc ((A : ℝ≥0∞) ^ s), ← ENNReal.rpow_add _ _
    (ENNReal.coe_ne_zero.2 hA.ne') ENNReal.coe_ne_top, add_neg_cancel, ENNReal.rpow_zero, one_mul]

include hA hC h in
/-- An upper partition rate is at most the mass exponent minus the Hausdorff dimension
of a set whose covering numbers are controlled by the partition sums. -/
theorem upperPartitionRate_le_sub_hausdorffDim :
    upperPartitionRate μ q 𝒬 hq start hstart h𝒬 hBorel ≤ (β : EReal) - hausdorffDim G := by
  apply EReal.le_of_forall_lt_iff_le.1
  intro t ht
  have hst : (↑(β - t) : EReal) < hausdorffDim G := by
    rw [EReal.coe_sub]
    apply (EReal.sub_lt_iff (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).2
    exact (add_comm (t : EReal) (hausdorffDim G)) ▸
      (EReal.sub_lt_iff (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).1 ht
  let s := β - t
  have hcover := eventually_triadic_coveringNumber_ge_of_lt_hausdorffDim hA hst
  apply EReal.le_of_forall_lt_iff_le.1
  intro u hu
  have htu : t < u := EReal.coe_lt_coe_iff.1 hu
  have hδ : 0 < u - t := sub_pos.2 htu
  have hCpos : 0 < (A : ℝ≥0∞) ^ (-s) * C := ENNReal.mul_pos
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 hA) ENNReal.coe_ne_top).ne' hC.ne'
  have hlower : ∀ᶠ n : ℕ in atTop,
      (3 : ℝ≥0∞) ^ (-(n : ℝ) * u) ≤ ∑ Q ∈ 𝒬 n, μ Q ^ q := by
    filter_upwards [h, hcover, eventually_triadic_power_le hCpos hδ] with n hn hcov hconst
    refine le_trans ?_ ((mul_le_mul' hcov le_rfl).trans hn)
    rw [triadicRadius_rpow, mul_mul_mul_comm, mul_comm _ ((3 : ℝ≥0∞) ^ (-(n : ℝ) * β)),
      triadic_power_mul, show β + -s = t by dsimp [s]; ring]
    calc
      (3 : ℝ≥0∞) ^ (-(n : ℝ) * u) =
          (3 : ℝ≥0∞) ^ (-(n : ℝ) * (u - t)) * (3 : ℝ≥0∞) ^ (-(n : ℝ) * t) := by
        rw [triadic_power_mul, sub_add_cancel]
      _ ≤ _ := mul_le_mul' hconst le_rfl
  rw [upperPartitionRate]
  refine limsup_le_of_le (h := ?_)
  apply ((tendsto_add_atTop_iff_nat start).2 tendsto_id).eventually hlower |>.mono
  intro n hn
  exact (partitionExponent_le_iff μ _ (by omega) hq (h𝒬 _ (by omega)) (hBorel _ (by omega)) u).2 hn

end MatrixChaos
