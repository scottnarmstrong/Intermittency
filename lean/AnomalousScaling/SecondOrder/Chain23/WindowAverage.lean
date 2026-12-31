module

public import AnomalousScaling.SecondOrder.Chain23.Pair
public import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.SecondOrder.Chain1.Average
import AnomalousScaling.Proof.Recurrence.Cells

/-!
# Window-to-cell averaging

The window estimates for the conditional slope in AZ
`sections/11-second-order.tex:198-203` are averaged over the grandchild
partition of the cells.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- A common window bound gives the corresponding bound for the uniform cell integral.
The observations may be extended nonnegative and finite almost everywhere. -/
theorem so_lintegral_window_average_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {F : (Ω × (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)) → ℝ≥0∞}
    (hF : ∀ i, AEMeasurable (fun ω ↦ F (ω, i)) μ)
    (hfin : ∀ i, ∀ᵐ ω ∂μ, F (ω, i) ≠ ⊤)
    {B : ℝ≥0∞}
    (hB : ∀ i : pairIndex d n L' L m,
      (∫⁻ ω, ENNReal.ofReal (cellAvg _ (fun y : pairCells d n L' i.1 ↦ (F (ω, ⟨i, y⟩)).toReal)) ∂μ) ≤ B) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ i, (∫⁻ ω, F (ω, i) ∂μ) ∂ν) ≤ B := by
  intro I ν
  let f (z : Ω × I) := (F z).toReal
  have hf (i : I) : AEMeasurable (fun ω ↦ f (ω, i)) μ := (hF i).ennreal_toReal
  have he (i : I) : (fun ω ↦ ENNReal.ofReal (f (ω, i))) =ᵐ[μ] fun ω ↦ F (ω, i) :=
    (hfin i).mono fun _ h ↦ ENNReal.ofReal_toReal h
  have h := so_lintegral_pairCellAvg_sections hs hf (fun _ ↦ ENNReal.toReal_nonneg)
  have he' : (fun i ↦ ∫⁻ ω, ENNReal.ofReal (f (ω, i)) ∂μ) =
      fun i ↦ ∫⁻ ω, F (ω, i) ∂μ := funext fun i ↦ lintegral_congr_ae (he i)
  change (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f (ω, ⟨i, y⟩)) ∂μ) =
    ∫⁻ i, (∫⁻ ω, ENNReal.ofReal (f (ω, i)) ∂μ) ∂ν at h
  rw [he'] at h
  rw [← h]
  exact so_lintegral_pair_le (f := fun ω i y ↦ f (ω, ⟨i, y⟩)) (fun i y ↦ hf ⟨i, y⟩) (fun _ _ _ ↦ ENNReal.toReal_nonneg) hB

end AnomalousScaling.SecondOrder
