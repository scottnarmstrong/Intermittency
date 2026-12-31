module

public import MatrixChaos.Frozen.Defs.partitionExponent
import MatrixChaos.Common.Partition.Scales
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Deterministic comparisons for the energy spectra

The finite-sum power comparison of §12 uses the extended-real conventions of the
partition exponents.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MatrixChaos.Spectra

/-- Raising the order by a factor at least one bounds the new partition sum. -/
theorem sum_partition_rpow_le {ι : Type*} (s : Finset ι) (m : ι → ℝ≥0∞)
    (q p : ℝ) (hp : 1 ≤ p) :
    ∑ i ∈ s, m i ^ (q * p) ≤ (∑ i ∈ s, m i ^ q) ^ p := by
  classical
  simp_rw [ENNReal.rpow_mul]
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp)]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add_right ih _).trans (ENNReal.add_rpow_le_rpow_add _ _ hp)

/-- A real lower bound at order `q` scales to a lower bound at order `q * p`. -/
theorem le_partitionExponent_mul_order {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (𝒬 : Finset (Set X)) {N : ℕ} (hN : 0 < N) (h𝒬 : 𝒬.Nonempty)
    (hBorel : ∀ Q ∈ 𝒬, MeasurableSet Q) {q p a : ℝ} (hq : q ≠ 0) (hp : 1 ≤ p)
    (ha : (a : EReal) ≤ partitionExponent μ q 𝒬 N hN hq h𝒬 hBorel) :
    ((p * a : ℝ) : EReal) ≤ partitionExponent μ (q * p) 𝒬 N hN
      (mul_ne_zero hq (zero_lt_one.trans_le hp).ne') h𝒬 hBorel := by
  rw [le_partitionExponent_iff] at ha ⊢
  calc
    _ ≤ (∑ Q ∈ 𝒬, μ Q ^ q) ^ p := sum_partition_rpow_le 𝒬 (μ ·) q p hp
    _ ≤ ((3 : ℝ≥0∞) ^ (-(N : ℝ) * a)) ^ p :=
      ENNReal.rpow_le_rpow ha (zero_le_one.trans hp)
    _ = _ := by rw [← ENNReal.rpow_mul]; congr 1; ring

end MatrixChaos.Spectra
