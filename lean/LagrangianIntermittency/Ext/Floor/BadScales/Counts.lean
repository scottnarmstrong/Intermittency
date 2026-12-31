module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset

/-! # Counting the bad scales

The last steps of the one-scale and separated-scale arguments in §9.4 use
measurability of finite site counts and a union bound over subsets of scales. -/

public section

namespace LagrangianIntermittency

open MeasureTheory
open scoped ENNReal

/-- Count the indices in a list or finite index set where the associated event occurs. -/
theorem floorBad_measurable_ncard {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (S : Set ι) (E : ι → Set Ω) (hE : ∀ i ∈ S, MeasurableSet (E i)) :
    Measurable (fun ω ↦ ({i | i ∈ S ∧ ω ∈ E i}.ncard : ℝ)) := by
  apply (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
  apply measurable_ncard.comp
  refine measurable_set_iff.2 fun i ↦ measurable_mem.2 ?_
  change MeasurableSet {ω | i ∈ S ∧ ω ∈ E i}
  by_cases hi : i ∈ S
  · have heq : {ω | i ∈ S ∧ ω ∈ E i} = E i := by
      ext ω
      simp only [Set.mem_ofPred_eq, hi, true_and]
    rw [heq]
    exact hE i hi
  · simpa only [Set.mem_ofPred_eq, hi, false_and, Set.ofPred_false] using
      (MeasurableSet.empty : MeasurableSet (∅ : Set Ω))

/-- The probability of bad events at a quarter of the indices is bounded by the
number of subsets times the largest intersection bound at that cardinality. -/
theorem floorBad_measure_count {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : Finset ι) (E : ι → Set Ω) (A : ℝ) (hA : 0 ≤ A)
    (hprod : ∀ S ⊆ I, μ (⋂ k ∈ S, E k) ≤ ENNReal.ofReal (Real.exp (-(A * S.card)))) :
    μ {ω | (I.card : ℝ) / 4 ≤ ({k | k ∈ I ∧ ω ∈ E k}.ncard : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(A / 4 - Real.log 2) * I.card)) := by
  classical
  let F := I.powerset.filter fun S ↦ (I.card : ℝ) / 4 ≤ S.card
  have hcover : {ω | (I.card : ℝ) / 4 ≤ ({k | k ∈ I ∧ ω ∈ E k}.ncard : ℝ)} ⊆
      ⋃ S ∈ F, ⋂ k ∈ S, E k := by
    intro ω hω
    let S := I.filter fun k ↦ ω ∈ E k
    have hc : (S : Set ι) = {k | k ∈ I ∧ ω ∈ E k} := by
      ext k
      simp only [S, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
    refine Set.mem_iUnion₂.2 ⟨S, Finset.mem_filter.2 ⟨
      Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩, ?_⟩
    · change (I.card : ℝ) / 4 ≤ ({k | k ∈ I ∧ ω ∈ E k}.ncard : ℝ) at hω
      rwa [← hc, Set.ncard_coe_finset] at hω
    · exact Set.mem_iInter₂.2 fun k hk ↦ (Finset.mem_filter.1 hk).2
  calc
    _ ≤ μ (⋃ S ∈ F, ⋂ k ∈ S, E k) := measure_mono hcover
    _ ≤ ∑ S ∈ F, μ (⋂ k ∈ S, E k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ F, ENNReal.ofReal (Real.exp (-(A * ((I.card : ℝ) / 4)))) := by
      refine Finset.sum_le_sum fun S hS ↦ (hprod S
        (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1)).trans ?_
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hS).2 hA)))
    _ ≤ (2 : ℝ≥0∞) ^ I.card * ENNReal.ofReal (Real.exp (-(A * ((I.card : ℝ) / 4)))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : F.card ≤ (2 : ℕ) ^ I.card :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset I)
      have hcoe : (F.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ I.card := by exact_mod_cast hcard
      simpa only [mul_comm] using mul_le_mul_right hcoe
        (ENNReal.ofReal (Real.exp (-(A * ((I.card : ℝ) / 4)))))
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.exp_nat_mul]
      rw [← Real.exp_add]
      congr 2
      ring

end LagrangianIntermittency
