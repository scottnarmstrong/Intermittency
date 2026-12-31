module

public import MatrixChaos.Frozen.Defs.partitionExponent
public import MatrixChaos.Frozen.Defs.upperBoxDim
import MatrixChaos.Common.Dimension.Box
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Power bounds on triadic scales -/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace MatrixChaos

/-- Positive triadic radii tend to zero from above. -/
theorem tendsto_triadicRadius {A : ℝ≥0} (hA : 0 < A) :
    Tendsto (fun n : ℕ => A / 3 ^ n) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · simpa only [div_eq_mul_inv, ← inv_pow, mul_zero] using
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (3 : ℝ≥0)⁻¹ < 1 by norm_num)).const_mul A
  · exact div_pos hA (by positivity)

private theorem log_triadic_power (n : ℕ) (s : ℝ) :
    ENNReal.log ((3 : ℝ≥0∞) ^ (-(n : ℝ) * s)) =
      -((s * ((n : ℝ) * Real.log 3) : ℝ) : EReal) := by
  have hlog : ENNReal.log (3 : ℝ≥0∞) = (Real.log 3 : EReal) := by
    simpa only [ENNReal.ofReal_ofNat] using
      ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 3)
  rw [ENNReal.log_rpow, hlog, ← EReal.coe_mul, ← EReal.coe_neg]
  congr 1
  ring

/-- The logarithmic partition exponent is antitone in the partition sum, also when the
sum is zero or infinite. -/
theorem le_partitionExponent_iff {X : Type*} [MeasurableSpace X] (μ : Measure X) {q : ℝ}
    (𝒬 : Finset (Set X)) {N : ℕ} (hN : 0 < N) (hq : q ≠ 0)
    (h𝒬 : 𝒬.Nonempty) (hBorel : ∀ Q ∈ 𝒬, MeasurableSet Q) (s : ℝ) :
    (s : EReal) ≤ partitionExponent μ q 𝒬 N hN hq h𝒬 hBorel ↔
      (∑ Q ∈ 𝒬, μ Q ^ q) ≤ (3 : ℝ≥0∞) ^ (-(N : ℝ) * s) := by
  have hp : (0 : EReal) < ((N * Real.log 3 : ℝ) : EReal) :=
    EReal.coe_pos.2 (mul_pos (by exact_mod_cast hN) (Real.log_pos (by norm_num)))
  rw [partitionExponent, EReal.le_div_iff_mul_le hp (EReal.coe_ne_top _),
    ← ENNReal.log_le_log_iff, log_triadic_power, ← EReal.coe_mul]
  conv_lhs => rw [← EReal.neg_le_neg_iff, neg_neg]

/-- A lower bound on the partition sum gives an upper bound on the logarithmic exponent. -/
theorem partitionExponent_le_iff {X : Type*} [MeasurableSpace X] (μ : Measure X) {q : ℝ}
    (𝒬 : Finset (Set X)) {N : ℕ} (hN : 0 < N) (hq : q ≠ 0)
    (h𝒬 : 𝒬.Nonempty) (hBorel : ∀ Q ∈ 𝒬, MeasurableSet Q) (s : ℝ) :
    partitionExponent μ q 𝒬 N hN hq h𝒬 hBorel ≤ (s : EReal) ↔
      (3 : ℝ≥0∞) ^ (-(N : ℝ) * s) ≤ ∑ Q ∈ 𝒬, μ Q ^ q := by
  have hp : (0 : EReal) < ((N * Real.log 3 : ℝ) : EReal) :=
    EReal.coe_pos.2 (mul_pos (by exact_mod_cast hN) (Real.log_pos (by norm_num)))
  rw [partitionExponent, EReal.div_le_iff_le_mul hp (EReal.coe_ne_top _),
    ← ENNReal.log_le_log_iff, log_triadic_power, mul_comm, ← EReal.coe_mul]
  conv_lhs => rw [← EReal.neg_le_neg_iff, neg_neg]

/-- The power of a triadic radius factors into a scale-independent term and the
power used to normalize the partition sum. -/
theorem triadicRadius_rpow (A : ℝ≥0) (n : ℕ) (s : ℝ) :
    ((↑(A / 3 ^ n) : ℝ≥0∞)) ^ s =
      (A : ℝ≥0∞) ^ s * (3 : ℝ≥0∞) ^ (-(n : ℝ) * s) := by
  have hn : (0 : ℝ≥0) < 3 ^ n := by positivity
  rw [ENNReal.coe_div hn.ne', ENNReal.coe_pow, ENNReal.coe_ofNat, div_eq_mul_inv,
    ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top (by simp), ENNReal.inv_rpow,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_neg, neg_mul]

private theorem coveringNumber_rpow_comparison {u v : ℝ≥0} (hu : 0 < u)
    (hvu : v ≤ u) (huv : u ≤ 3 * v) (s : ℝ) :
    (v : ℝ≥0∞) ^ (-s) ≤ max 1 ((3 : ℝ≥0∞) ^ s) * (u : ℝ≥0∞) ^ (-s) := by
  by_cases hs : 0 ≤ s
  · have hdiv : u / 3 ≤ v := (div_le_iff₀ (by norm_num)).2 (by simpa [mul_comm] using huv)
    have hdiv' : (↑(u / 3) : ℝ≥0∞) ^ s ≤ (v : ℝ≥0∞) ^ s :=
      ENNReal.rpow_le_rpow (by exact_mod_cast hdiv) hs
    rw [ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
      div_eq_mul_inv, ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top (by simp),
      ENNReal.inv_rpow] at hdiv'
    have h := ENNReal.inv_le_inv.2 hdiv'
    rw [← ENNReal.rpow_neg, ENNReal.mul_inv (Or.inl (by
      exact (ENNReal.rpow_pos (by exact_mod_cast hu) ENNReal.coe_ne_top).ne'))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hs ENNReal.coe_ne_top)), inv_inv,
      ← ENNReal.rpow_neg, mul_comm] at h
    exact h.trans (mul_le_mul' (le_max_right _ _) le_rfl)
  · calc
      (v : ℝ≥0∞) ^ (-s) ≤ (u : ℝ≥0∞) ^ (-s) :=
        ENNReal.rpow_le_rpow (by exact_mod_cast hvu) (by linarith)
      _ ≤ _ := le_mul_of_one_le_left' (le_max_left _ _)

/-- It suffices to bound covering numbers at the triadic radii. -/
theorem upperBoxDim_le_of_eventually_triadic_coveringNumber_le {X : Type*} [EMetricSpace X]
    {G : Set X} {A : ℝ≥0} (hA : 0 < A) {C : ℝ≥0∞} (hC : C ≠ ⊤) {s : ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      (Metric.coveringNumber (A / 3 ^ n) G : ℝ≥0∞) ≤ C * (↑(A / 3 ^ n) : ℝ≥0∞) ^ (-s)) :
    upperBoxDim G ≤ (s : EReal) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  have hC' : C * max 1 ((3 : ℝ≥0∞) ^ s) ≠ ⊤ := by
    refine ENNReal.mul_ne_top hC (max_lt_iff.2 ⟨by simp, ?_⟩).ne
    exact lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by simp))
  apply upperBoxDim_le_of_eventually_coveringNumber_le hC'
  have hnear : ∀ᶠ u in 𝓝[>] (0 : ℝ≥0), u ∈ Ioo 0 (A / 3 ^ M) :=
    (nhdsGT_basis _).mem_of_mem (div_pos hA (by positivity))
  filter_upwards [hnear] with u hu
  have hex : ∃ n : ℕ, A / 3 ^ (M + n) ≤ u := by
    have hsmall := ((tendsto_nhdsWithin_iff.1 (tendsto_triadicRadius hA)).1.comp
      ((tendsto_add_atTop_iff_nat M).2 tendsto_id)).eventually (eventually_lt_nhds hu.1)
    obtain ⟨n, hn⟩ := hsmall.exists
    exact ⟨n, by simpa [add_comm] using hn.le⟩
  let n := Nat.find hex
  have hn : A / 3 ^ (M + n) ≤ u := Nat.find_spec hex
  have hnu : u ≤ 3 * (A / 3 ^ (M + n)) := by
    have hn0 : n ≠ 0 := by
      intro hz
      exact hu.2.not_ge (by simpa only [hz, add_zero] using hn)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hprev : ¬ A / 3 ^ (M + k) ≤ u := Nat.find_min hex (by omega)
    rw [hk, show M + (k + 1) = M + k + 1 by omega, pow_succ]
    have heq : 3 * (A / (3 ^ (M + k) * 3)) = A / 3 ^ (M + k) := by
      rw [← div_div, mul_comm, div_mul_cancel₀ _ (by norm_num)]
    rw [heq]
    exact (lt_of_not_ge hprev).le
  calc
    (Metric.coveringNumber u G : ℝ≥0∞) ≤ (Metric.coveringNumber (A / 3 ^ (M + n)) G : ℝ≥0∞) :=
      ENat.toENNReal_mono (Metric.coveringNumber_anti hn)
    _ ≤ C * (↑(A / 3 ^ (M + n)) : ℝ≥0∞) ^ (-s) := hM _ (by omega)
    _ ≤ C * max 1 ((3 : ℝ≥0∞) ^ s) * (u : ℝ≥0∞) ^ (-s) := by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (coveringNumber_rpow_comparison hu.1 hn hnu s)

end MatrixChaos
