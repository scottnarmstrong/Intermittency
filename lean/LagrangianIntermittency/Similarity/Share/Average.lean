module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Corollaries.LLN.Samp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The law of a uniformly chosen cell (`04-similarity.tex:118-123`)

`cellLaw P C Y` is the average over a finite set `C` of cells of the laws `P ∘ (Y y)⁻¹`: the law of
`Y Q` for `Q` uniform in `C` and independent of the randomness. Integrals against it are the
cell averages `cellAvg` of the integrals (`integral_cellLaw`). -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency.Share

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The law of `Y Q`, `Q` uniform in the finite set `C`, independent of `P`. -/
@[expose] noncomputable def cellLaw (P : Measure Ω) {C : Set (Fin d → ℤ)} (hC : C.Finite)
    (Y : (Fin d → ℤ) → Ω → ℝ) : Measure ℝ :=
  (Nat.card C : ℝ≥0∞)⁻¹ • ∑ y ∈ hC.toFinset, P.map (Y y)

variable {P : Measure Ω} {C : Set (Fin d → ℤ)} {hC : C.Finite} {Y : (Fin d → ℤ) → Ω → ℝ}

theorem isProbabilityMeasure_cellLaw [IsProbabilityMeasure P] (hne : C.Nonempty)
    (hY : ∀ y ∈ C, AEMeasurable (Y y) P) : IsProbabilityMeasure (cellLaw P hC Y) := by
  refine ⟨?_⟩
  have hcard : (Nat.card C : ℝ≥0∞) = hC.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card C hC]
  have hpos : 0 < hC.toFinset.card := Finset.card_pos.2 ⟨hne.some, hC.mem_toFinset.2 hne.some_mem⟩
  rw [cellLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul, hcard,
    Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun y hy ↦ by
      rw [Measure.map_apply_of_aemeasurable (hY y (hC.mem_toFinset.1 hy)) MeasurableSet.univ]
      simp]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _)

/-- Integrals against `cellLaw` are the cell averages of the integrals. -/
theorem integral_cellLaw [IsProbabilityMeasure P] (hne : C.Nonempty) {f : ℝ → ℝ} (hf : Measurable f)
    (hY : ∀ y ∈ C, AEMeasurable (Y y) P) (hint : ∀ y ∈ C, Integrable (fun ω ↦ f (Y y ω)) P) :
    Integrable f (cellLaw P hC Y) ∧
      ∫ x, f x ∂cellLaw P hC Y = ∫ ω, cellAvg C (fun y ↦ f (Y y ω)) ∂P := by
  have hcard : (Nat.card C : ℝ≥0∞) = hC.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card C hC]
  have hpos : (Nat.card C : ℝ≥0∞)⁻¹ ≠ ∞ := by
    rw [Ne, ENNReal.inv_eq_top, Nat.cast_eq_zero]
    exact (Nat.card_pos_iff.2 ⟨⟨hne.some, hne.some_mem⟩, hC.to_subtype⟩).ne'
  have hmap : ∀ y ∈ hC.toFinset, Integrable f (P.map (Y y)) := fun y hy ↦ by
    rw [integrable_map_measure hf.aestronglyMeasurable (hY y (hC.mem_toFinset.1 hy))]
    exact hint y (hC.mem_toFinset.1 hy)
  refine ⟨?_, ?_⟩
  · rw [cellLaw]
    exact (integrable_finsetSum_measure.2 hmap).smul_measure hpos
  · rw [cellLaw, integral_smul_measure, integral_finsetSum_measure hmap, hcard]
    have e : ∀ ω, cellAvg C (fun y ↦ f (Y y ω)) = (∑ y ∈ hC.toFinset, f (Y y ω)) / hC.toFinset.card :=
      fun ω ↦ IntermittentField.Corollaries.LLN.cellAvg_eq_sum hC fun y ↦ f (Y y ω)
    simp_rw [e]
    rw [integral_div, integral_finsetSum _ fun y hy ↦ hint y (hC.mem_toFinset.1 hy)]
    rw [Finset.sum_congr rfl fun y hy ↦
      integral_map (hY y (hC.mem_toFinset.1 hy)) hf.aestronglyMeasurable]
    simp [ENNReal.toReal_inv, div_eq_inv_mul]

theorem cellAvg_congr {f g : (Fin d → ℤ) → ℝ} (h : ∀ y ∈ C, f y = g y) :
    cellAvg C (fun y ↦ f y) = cellAvg C (fun y ↦ g y) := by
  unfold cellAvg
  congr 1
  exact finsum_congr fun y : C ↦ h y y.2

theorem cellAvg_nonneg (hC : C.Finite) {F : (Fin d → ℤ) → ℝ} (h : ∀ y ∈ C, 0 ≤ F y) :
    0 ≤ cellAvg C (fun y ↦ F y) := by
  rw [IntermittentField.Corollaries.LLN.cellAvg_eq_sum hC]
  exact div_nonneg (Finset.sum_nonneg fun y hy ↦ h y (hC.mem_toFinset.1 hy)) (Nat.cast_nonneg _)

theorem integrable_cellAvg (hC : C.Finite) {F : (Fin d → ℤ) → Ω → ℝ}
    (h : ∀ y ∈ C, Integrable (F y) P) : Integrable (fun ω ↦ cellAvg C (fun y ↦ F y ω)) P := by
  have e : ∀ ω, cellAvg C (fun y ↦ F y ω) = (∑ y ∈ hC.toFinset, F y ω) / hC.toFinset.card :=
    fun ω ↦ IntermittentField.Corollaries.LLN.cellAvg_eq_sum hC fun y ↦ F y ω
  simp_rw [e]
  exact (integrable_finsetSum _ fun y hy ↦ h y (hC.mem_toFinset.1 hy)).div_const _

theorem ae_nonneg_cellLaw (hY : ∀ y ∈ C, AEMeasurable (Y y) P) (h : ∀ y ∈ C, ∀ ω, 0 ≤ Y y ω) :
    ∀ᵐ x ∂cellLaw P hC Y, 0 ≤ x := by
  rw [ae_iff]
  have : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext; simp
  rw [this, cellLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_zero fun y hy ↦ ?_, smul_zero]
  rw [Measure.map_apply_of_aemeasurable (hY y (hC.mem_toFinset.1 hy)) measurableSet_Iio]
  have : Y y ⁻¹' Set.Iio 0 = ∅ := by
    ext ω; simpa using h y (hC.mem_toFinset.1 hy) ω
  rw [this, measure_empty]

end LagrangianIntermittency.Share
