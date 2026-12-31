module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Exponents.Existence.Holder
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects

/-!
# `𝒮⁰_p(N)` as a cell-averaged moment (08:271-272)

For `γ` small, `inviscidStructureFn M e' p N` is `exexistMom` of the finite family of
`|𝔹_Qᵗ e'|`, `Q ∈ 𝒞_{-N}(□_0)`; the family is nonnegative and a.e. measurable.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- The structure function is the cell-averaged moment of a finite family of nonnegative
a.e. measurable variables. -/
theorem exexist_cells (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (e' : Vec d) (N : ℤ) (hN : 2 ≤ N),
      ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : ι → (ℤ → ShellField d) → ℝ),
        (∀ i ω, 0 ≤ g i ω) ∧ (∀ i, AEMeasurable (g i) M.P.toMeasure) ∧
        ∀ p : ℝ, inviscidStructureFn M e' p N hN = exexistMom M.P.toMeasure g p := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, HM⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' N hN ↦ ?_⟩
  set S := cellIndex d (-N) (-2) with hS
  have hfin : S.Finite := finite_cellIndex d (-N) (-2)
  have hmem : ∀ y : S, (y : Fin d → ℤ) - 0 ∈ cellIndex d (-N) (0 - 2) := fun y ↦ by
    simp
  have hne : Nonempty S := by
    refine ⟨⟨0, ?_⟩⟩
    change ((3 : ℝ) ^ (-N) • fun i ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) ∈ openCubeSet (originCube d (-2))
    simp only [mem_openCubeSet_originCube_iff]
    intro i
    simp only [Pi.smul_apply, Pi.zero_apply, Int.cast_zero, smul_zero]
    constructor <;> nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 3) (-2 : ℤ)]
  have := hfin.to_subtype
  have := Fintype.ofFinite S
  refine ⟨S, inferInstance, hne, fun y ω ↦
    vecNorm (matVecMul (matTranspose (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e'),
    fun y ω ↦ vecNorm_nonneg _, fun y ↦ ?_, fun p ↦ ?_⟩
  · have hz0 : latticePt (-N) (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero (-N)
    have hsub : cube (latticePt (-N) (y : Fin d → ℤ)) (-N) ⊆ cube 0 0 := by
      simpa [hz0] using (gndesc_cell_subset (n := -N) (s := 0) (x := 0) (by omega) (hmem y)).2
    have hv : Continuous fun B : Mat d ↦ vecNorm (matVecMul (matTranspose B) e') := by
      unfold vecNorm matVecMul matTranspose; fun_prop
    exact HM γ hγ hle M hM hrot (-N) y hsub _ hv
  · simp only [inviscidStructureFn, exexistMom, cellAvg, finsum_eq_sum_of_fintype,
      Nat.card_eq_fintype_card]
    congr

end IntermittentField
