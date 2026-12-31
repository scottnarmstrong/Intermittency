module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # The finite-cover moment loss in the omission load -/

public section

namespace SpontaneousStochasticity.Omit

open MeasureTheory
open scoped ENNReal

/-- A maximum of finitely many local quantities costs the cover cardinality
to the power one twenty-fourth. No independence of the local quantities
is needed. -/
theorem omission_cover_moment {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Finset ι) (G : ι → Ω → ℝ≥0∞) (C : ℝ≥0∞)
    (hG : ∀ i ∈ T, AEMeasurable (G i) μ)
    (hC : ∀ i ∈ T, (∫⁻ ω, (G i ω) ^ (24 : ℕ) ∂μ) ^ (1 / 24 : ℝ) ≤ C) :
    AEMeasurable (fun ω => T.sup (fun i => G i ω)) μ ∧
      (∫⁻ ω, (T.sup (fun i => G i ω)) ^ (24 : ℕ) ∂μ) ^ (1 / 24 : ℝ) ≤
        (T.card : ℝ≥0∞) ^ (1 / 24 : ℝ) * C := by
  classical
  constructor
  · induction T using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty, bot_eq_zero] using (aemeasurable_const (b := (0 : ℝ≥0∞)))
    | insert i T hi hT =>
      simpa only [Finset.sup_insert] using
        (hG i (Finset.mem_insert_self _ _)).max (hT
          (fun k hk => hG k (Finset.mem_insert_of_mem hk))
          (fun k hk => hC k (Finset.mem_insert_of_mem hk)))
  have hp (i : ι) (hi : i ∈ T) : ∫⁻ ω, (G i ω) ^ (24 : ℕ) ∂μ ≤ C ^ (24 : ℕ) := by
    have H := ENNReal.rpow_le_rpow (hC i hi) (by norm_num : (0 : ℝ) ≤ 24)
    rw [← ENNReal.rpow_mul, show (1 / 24 : ℝ) * 24 = 1 by norm_num, ENNReal.rpow_one] at H
    norm_num only [← ENNReal.rpow_natCast] at H ⊢
    exact H
  have hb (ω : Ω) : (T.sup (fun i => G i ω)) ^ (24 : ℕ) ≤ ∑ i ∈ T, (G i ω) ^ (24 : ℕ) := by
    obtain rfl | hT := T.eq_empty_or_nonempty
    · simp
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hT (fun i => G i ω)
    rw [← Finset.sup'_eq_sup hT, he]
    exact Finset.single_le_sum (f := fun i => (G i ω) ^ (24 : ℕ)) (fun _ _ => bot_le) hi
  have he : ∫⁻ ω, (T.sup (fun i => G i ω)) ^ (24 : ℕ) ∂μ ≤ (T.card : ℝ≥0∞) * C ^ (24 : ℕ) := by
    refine (lintegral_mono hb).trans ?_
    rw [lintegral_finsetSum' _ (fun i hi => (hG i hi).pow_const _)]
    calc
      _ ≤ ∑ _i ∈ T, C ^ (24 : ℕ) := Finset.sum_le_sum hp
      _ = _ := by simp
  refine (ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 1 / 24)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

end SpontaneousStochasticity.Omit
