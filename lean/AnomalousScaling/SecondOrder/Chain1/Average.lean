module

public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.LinearIdentity

/-!
# Averaging window estimates

Finite averages of the cell moments in AZ `sections/11-second-order.tex:207-209`.
The pair index can be taken from any two consecutive partitions of the same ambient cube.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- A common window bound gives the same bound after averaging all cells. -/
theorem so_lintegral_pair_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {n k₀ k m : ℤ}
    (f : Ω → ∀ i : pairIndex d n k₀ k m, pairCells d n k₀ i.1 → ℝ)
    (hf : ∀ i y, AEMeasurable (fun ω ↦ f ω i y) μ) (h₀ : ∀ ω i y, 0 ≤ f ω i y)
    {B : ℝ≥0∞}
    (hB : ∀ i, ∫⁻ ω, ENNReal.ofReal (cellAvg _ (f ω i)) ∂μ ≤ B) :
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (f ω)) ∂μ) ≤ B := by
  classical
  let I := pairIndex d n k₀ k m
  let : Fintype I := @Fintype.ofFinite I (Proof.finite_pairIndex d n k₀ k m)
  let : Nonempty I := Proof.recurrence_nonempty_pairIndex d n k₀ k m
  let G (i : I) (ω : Ω) := cellAvg _ (f ω i)
  have hG₀ (i : I) (ω : Ω) : 0 ≤ G i ω := by
    refine div_nonneg (finsum_nonneg fun y ↦ h₀ ω i y) (Nat.cast_nonneg _)
  have hGm (i : I) : AEMeasurable (G i) μ := by
    let : Fintype (pairCells d n k₀ i.1) := @Fintype.ofFinite _ (Proof.finite_pairCells i.1)
    simp only [G, cellAvg, finsum_eq_sum_of_fintype, div_eq_mul_inv]
    exact (Finset.aemeasurable_fun_sum _ fun y _ ↦ hf i y).mul_const _
  have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  have hc : (Fintype.card I : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h (ω : Ω) : ENNReal.ofReal (pairCellAvg (f ω)) =
      (∑ i : I, ENNReal.ofReal (G i ω)) * (Fintype.card I : ℝ≥0∞)⁻¹ := by
    rw [Proof.pairCellAvg_eq_pairAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
      ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hG₀ i ω,
      ENNReal.ofReal_natCast, div_eq_mul_inv]
  simp only [h]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc),
    lintegral_finsetSum' _ fun i _ ↦ (hGm i).ennreal_ofReal]
  refine (mul_le_mul' (Finset.sum_le_sum fun i _ ↦ hB i) le_rfl).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card I : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), mul_one]

/-- Pull a constant that is common to all cells of a window outside its normalized sum. -/
theorem so_cellAvg_mul {d : ℕ} {n k : ℤ} (i : (Fin d → ℤ) × (Fin d → ℤ))
    (X : ℝ) (f : pairCells d n k i → ℝ) :
    cellAvg _ (fun y ↦ X * f y) = X * cellAvg _ f := by
  classical
  let : Fintype (pairCells d n k i) := @Fintype.ofFinite _ (Proof.finite_pairCells i)
  rw [cellAvg, cellAvg, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.mul_sum, mul_div_assoc]

end AnomalousScaling.SecondOrder
