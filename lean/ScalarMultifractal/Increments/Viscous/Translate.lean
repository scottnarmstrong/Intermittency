module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Prelim.Pullback.Environment
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Block.Decoupling.Reindex
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Prelim.Pullback.Cells
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix

/-! # Translation of the matrices of a window (Section 11.3)

Source: `sections/11-increments.tex`, Section 11.3. The matrices of the window of a cell
are those of the centred window in the translated environment, and the translation preserves the law. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Viscous

variable {d : ℕ}

/-- The matrix of a cell of the window of `3^k z` is the one of the centred window in the
translated environment. -/
theorem cubeMatrix_translate [NeZero d] {ν : ℝ} (hν : 0 < ν) {n k m : ℤ} (hn : n ≤ k) (hm : n + 2 ≤ m) (z : Fin d → ℤ)
    {i : Fin d → ℤ} (hi : i - 0 ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
    cubeMatrix hν m (latticePt k z) (cube (latticePt n (i + dcScale n k z)) n) ω =
      cellMatrix hν hm hi (envPull 1 (latticePt k z) ω) := by
  have hzi : dcScale n k z + i - dcScale n k z ∈ cellIndex d n (m - 2) := by
    rwa [add_sub_cancel_left, ← sub_zero i]
  have h := cellMatrix_translate hν hm (dcScale n k z) hi hzi ω
  rw [← cubeMatrix_eq_cellMatrix hν hm hzi ω, latticePt_dcScale hn] at h
  rw [add_comm, h]
  exact congrArg (fun y ↦ cellMatrix hν hm hi (envPull 1 y ω)) (latticePt_dcScale hn z)

/-- An average over the cells of a cell, by their positions in the cell. -/
theorem cellAvg_lowCellsOf {n k : ℤ} (hn : n ≤ k) (z : Fin d → ℤ) (F : (Fin d → ℤ) → ℝ) :
    (cellAvg (lowCellsOf n k z) fun y ↦ F y) = cellAvg (cellIndex d n k) fun i ↦ F (i + dcScale n k z) := by
  have hinj : Function.Injective fun i : Fin d → ℤ ↦ i + dcScale n k z := add_left_injective _
  have h (s : Set (Fin d → ℤ)) (G : (Fin d → ℤ) → ℝ) : (cellAvg s fun y ↦ G y) = (∑ᶠ y ∈ s, G y) / s.ncard := by
    rw [cellAvg, ← finsum_set_coe_eq_finsum_mem]
    rfl
  rw [h, h _ fun i ↦ F (i + dcScale n k z), lowCellsOf_eq_image hn, finsum_mem_image hinj.injOn,
    Set.ncard_image_of_injective _ hinj]

/-- A count of the cells of a cell, by their positions in the cell. -/
theorem ncard_lowCellsOf {n k : ℤ} (hn : n ≤ k) (z : Fin d → ℤ) (p : (Fin d → ℤ) → Prop) :
    {y | y ∈ lowCellsOf n k z ∧ p y}.ncard = {i | i ∈ cellIndex d n k ∧ p (i + dcScale n k z)}.ncard := by
  have hinj : Function.Injective fun i : Fin d → ℤ ↦ i + dcScale n k z := add_left_injective _
  rw [← Set.ncard_image_of_injective {i | i ∈ cellIndex d n k ∧ p (i + dcScale n k z)} hinj]
  congr 1
  ext y
  rw [lowCellsOf_eq_image hn]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hp⟩
    exact ⟨i, ⟨hi, hp⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, hp⟩

/-- An event which contains the translate of an event of probability at least `1 - ρ` fails with a probability at
most `ρ`. -/
theorem measure_translate_le (M : ABKModel d) (hR : IsRotationInvariant M) (x : Vec d) {G : Set (ℤ → ShellField d)}
    (hG : MeasurableSet G) {ρ : ℝ} (hP : ENNReal.ofReal (1 - ρ) ≤ M.P.toMeasure G)
    {A : Set (ℤ → ShellField d)} (hA : ∀ ω, envPull 1 x ω ∈ G → ω ∈ A) :
    M.P.toMeasure Aᶜ ≤ ENNReal.ofReal ρ := by
  have hsub : Aᶜ ⊆ envPull 1 x ⁻¹' Gᶜ := fun ω hω hG' ↦ hω (hA ω hG')
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply (measurable_envPull 1 x) hG.compl, map_envPull M hR (one_mem _) x,
    prob_compl_eq_one_sub hG, tsub_le_iff_left]
  refine le_trans ?_ (add_le_add hP le_rfl)
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_le_ofReal (by linarith only)).trans ENNReal.ofReal_add_le

end ScalarMultifractal.Viscous
