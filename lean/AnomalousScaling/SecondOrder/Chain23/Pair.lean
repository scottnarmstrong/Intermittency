module

public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.SecondOrder.Slopes.Data

/-!
# Section integrals for the pair-cell average

The order of integration used in the conditional estimates of
AZ `sections/11-second-order.tex:221-229`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Write a pair-cell average of nonnegative observations as a normalized counting integral
of the individual environment integrals. -/
theorem so_lintegral_pairCellAvg_sections {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {f : (Ω × (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)) → ℝ}
    (hf : ∀ i, AEMeasurable (fun ω ↦ f (ω, i)) μ) (hn : ∀ z, 0 ≤ f z) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f (ω, ⟨i, y⟩)) ∂μ) =
      ∫⁻ i, (∫⁻ ω, ENNReal.ofReal (f (ω, i)) ∂μ) ∂ν := by
  classical
  intro I ν
  let : Fintype I := @Fintype.ofFinite I (Proof.finite_pairCellSigma d n L' L m)
  let : Nonempty I := ⟨(Proof.pairCellEquiv hs).symm ⟨0, so_zero_mem_cellIndex _ _⟩⟩
  have hc : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpoint (ω : Ω) : ENNReal.ofReal (pairCellAvg fun i y ↦ f (ω, ⟨i, y⟩)) =
      (∑ i : I, ENNReal.ofReal (f (ω, i))) * (Nat.card I : ℝ≥0∞)⁻¹ := by
    rw [Proof.pairCellAvg_eq_sum, ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hn (ω, i)), Nat.card_eq_fintype_card, div_eq_mul_inv]
  simp_rw [hpoint]
  rw [lintegral_mul_const'' _ (Finset.univ.aemeasurable_fun_sum fun i _ ↦ (hf i).ennreal_ofReal),
    lintegral_finsetSum' _ (fun i _ ↦ (hf i).ennreal_ofReal)]
  change _ = ∫⁻ i, (∫⁻ ω, ENNReal.ofReal (f (ω, i)) ∂μ) ∂(Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_count, tsum_fintype, mul_comm]

end AnomalousScaling.SecondOrder
