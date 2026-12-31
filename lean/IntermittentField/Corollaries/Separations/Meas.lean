module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Descent.Startup
public import IntermittentField.Genealogy.Split.Basic

/-! # A jointly measurable version of the cell matrices

The cube matrices `cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n)` are a.e. measurable in the shells
for each cell index `z`; the cell indices are countable, so there is one function measurable in
`(z, ω)` which agrees with them almost surely for all cells inside `□_{m-2}` at once. It lets us use
Fubini in the variables `(ω, x₁, G)` of Corollary 3.11.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

noncomputable section

variable {d : ℕ}

open Classical in
/-- A measurable version of the cube matrix of the cell with index `z` (zero if the cell is not in `□_m`). -/
@[expose] def crsepnC [NeZero d] (M : ABKModel d) (m n : ℤ) (z : Fin d → ℤ)
    (ω : ℤ → ShellField d) : Mat d :=
  if h : cube (latticePt n z) n ⊆ cube (0 : Vec d) m then
    (gndesc_aemeasurable_cubeMatrix M m 0 (gnsplit_measurableSet_cube _ _) h).mk _ ω
  else 0

theorem crsepnC_measurable [NeZero d] (M : ABKModel d) (m n : ℤ) :
    Measurable fun p : (Fin d → ℤ) × (ℤ → ShellField d) ↦ crsepnC M m n p.1 p.2 := by
  refine measurable_from_prod_countable_right fun z ↦ ?_
  by_cases h : cube (latticePt n z) n ⊆ cube (0 : Vec d) m
  · simp only [crsepnC, h, dite_true]
    exact (gndesc_aemeasurable_cubeMatrix M m 0 (gnsplit_measurableSet_cube _ _) h).measurable_mk
  · simp only [crsepnC, h, dite_false]
    exact measurable_const

theorem crsepnC_ae [NeZero d] (M : ABKModel d) {m n : ℤ} (hn : n ≤ m - 2) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ x ∈ cube (0 : Vec d) (m - 2),
      crsepnC M m n (cellOf n x) ω =
        cubeMatrix M.nu_pos m 0 (cube (latticePt n (cellOf n x)) n) ω := by
  have : ∀ᵐ ω ∂M.P.toMeasure, ∀ z : Fin d → ℤ, cube (latticePt n z) n ⊆ cube (0 : Vec d) m →
      crsepnC M m n z ω = cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω := by
    rw [ae_all_iff]
    intro z
    by_cases h : cube (latticePt n z) n ⊆ cube (0 : Vec d) m
    · filter_upwards [(gndesc_aemeasurable_cubeMatrix M m 0 (gnsplit_measurableSet_cube _ _)
        h).ae_eq_mk] with ω hω _
      simpa only [crsepnC, h, dite_true] using hω.symm
    · exact Filter.Eventually.of_forall fun ω h' ↦ absurd h' h
  filter_upwards [this] with ω hω x hx
  refine hω _ ?_
  have h1 := gndesc_cellOf_mem hn hx
  rw [← gndesc_cellIndex_eq hn] at h1
  exact h1.trans (gnsplit_cube_mono (by omega))

end

end IntermittentField
