module

public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Sampling

/-! # Combining expected pair-cell averages (`06:29`)

If `F ≤ 3(f₁ + f₂ + f₃)` pointwise, the expected pair-cell average of `F` is at most `3` times the sum of the expected pair-cell
averages; and an expectation bound for each `(i, y)` of the form `E f ≤ E g · c` passes to the pair-cell averages.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {n L' L m : ℤ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A termwise bound `E f ≤ E g · c` passes to the pair-cell averages. -/
theorem gndesc_lintegral_pairCellAvg_le {f g : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → Ω → ℝ}
    (hf : ∀ i y, AEMeasurable (f i y) μ) (hg : ∀ i y, AEMeasurable (g i y) μ)
    (hf0 : ∀ i y ω, 0 ≤ f i y ω) (hg0 : ∀ i y ω, 0 ≤ g i y ω) (c : ℝ≥0∞)
    (h : ∀ i y, ∫⁻ ω, ENNReal.ofReal (f i y ω) ∂μ ≤ (∫⁻ ω, ENNReal.ofReal (g i y ω) ∂μ) * c) :
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f i y ω) ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ g i y ω) ∂μ) * c := by
  have := Proof.finite_pairCellSigma d n L' L m
  let := Fintype.ofFinite (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  rw [gndesc_lintegral_pairCellAvg f hf hf0, gndesc_lintegral_pairCellAvg g hg hg0]
  simp only [finsum_eq_sum_of_fintype]
  calc _ ≤ _ * ∑ iy : (Σ i : pairIndex d n L' L m, pairCells d n L' i.1),
        (∫⁻ ω, ENNReal.ofReal (g iy.1 iy.2 ω) ∂μ) * c := by
        gcongr with iy
        exact h iy.1 iy.2
    _ = _ := by rw [← Finset.sum_mul, ← mul_assoc]

/-- `F ≤ 3 (f₁ + f₂ + f₃)` pointwise gives the corresponding bound for the expected pair-cell averages. -/
theorem gndesc_lintegral_pairCellAvg_le3 {F f₁ f₂ f₃ : ∀ i : pairIndex d n L' L m,
      pairCells d n L' i.1 → Ω → ℝ} (h₁ : ∀ i y, AEMeasurable (f₁ i y) μ)
    (h₂ : ∀ i y, AEMeasurable (f₂ i y) μ)
    (hF : ∀ i y ω, F i y ω ≤ 3 * (f₁ i y ω + f₂ i y ω + f₃ i y ω))
    (h10 : ∀ i y ω, 0 ≤ f₁ i y ω) (h20 : ∀ i y ω, 0 ≤ f₂ i y ω) (h30 : ∀ i y ω, 0 ≤ f₃ i y ω)
    {b₁ b₂ b₃ : ℝ≥0∞}
    (e₁ : ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f₁ i y ω) ∂μ ≤ b₁)
    (e₂ : ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f₂ i y ω) ∂μ ≤ b₂)
    (e₃ : ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f₃ i y ω) ∂μ ≤ b₃) :
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ F i y ω) ∂μ ≤ 3 * (b₁ + b₂ + b₃) := by
  have := Proof.finite_pairCellSigma d n L' L m
  let := Fintype.ofFinite (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  have hpt : ∀ (G : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ), pairCellAvg G =
      (∑ iy : (Σ i : pairIndex d n L' L m, pairCells d n L' i.1), G iy.1 iy.2) /
        Fintype.card (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) := fun G ↦
    Proof.pairCellAvg_eq_sum
  have hle : ∀ ω, pairCellAvg (fun i y ↦ F i y ω) ≤ 3 * (pairCellAvg (fun i y ↦ f₁ i y ω) +
      pairCellAvg (fun i y ↦ f₂ i y ω) + pairCellAvg (fun i y ↦ f₃ i y ω)) := fun ω ↦ by
    simp only [hpt, ← add_div, ← Finset.sum_add_distrib, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (Finset.sum_le_sum fun iy _ ↦ hF iy.1 iy.2 ω).trans_eq (by rw [Finset.mul_sum])
  have hnn : ∀ (G : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ), (∀ i y, 0 ≤ G i y) →
      0 ≤ pairCellAvg G := fun G hG ↦ by
    rw [hpt]
    exact div_nonneg (Finset.sum_nonneg fun iy _ ↦ hG _ _) (Nat.cast_nonneg _)
  have m₁ := gndesc_aemeasurable_pairCellAvg h₁
  have m₂ := gndesc_aemeasurable_pairCellAvg h₂
  calc _ ≤ ∫⁻ ω, 3 * (ENNReal.ofReal (pairCellAvg fun i y ↦ f₁ i y ω) +
        ENNReal.ofReal (pairCellAvg fun i y ↦ f₂ i y ω) +
        ENNReal.ofReal (pairCellAvg fun i y ↦ f₃ i y ω)) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        have n₁ := hnn (fun i y ↦ f₁ i y ω) fun i y ↦ h10 i y ω
        have n₂ := hnn (fun i y ↦ f₂ i y ω) fun i y ↦ h20 i y ω
        have n₃ := hnn (fun i y ↦ f₃ i y ω) fun i y ↦ h30 i y ω
        refine (ENNReal.ofReal_le_ofReal (hle ω)).trans ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) n₃,
          ENNReal.ofReal_add n₁ n₂]
        simp
    _ = 3 * (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f₁ i y ω) ∂μ +
        ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f₂ i y ω) ∂μ +
        ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f₃ i y ω) ∂μ) := by
        have key : ∀ a b c : Ω → ℝ≥0∞, AEMeasurable a μ → AEMeasurable b μ →
            ∫⁻ ω, (a ω + b ω + c ω) ∂μ = ∫⁻ ω, a ω ∂μ + ∫⁻ ω, b ω ∂μ + ∫⁻ ω, c ω ∂μ :=
          fun a b c ha hb ↦ by rw [lintegral_add_left' (f := fun ω ↦ a ω + b ω) (ha.add hb), lintegral_add_left' ha]
        rw [lintegral_const_mul' _ _ (by simp), key _ _ _ m₁.ennreal_ofReal m₂.ennreal_ofReal]
    _ ≤ _ := by gcongr

end IntermittentField
