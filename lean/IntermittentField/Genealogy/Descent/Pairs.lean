module

public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Genealogy.Descent.Tile
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Frozen.sub_mem_cellIndex

/-! # The pairs `(i, y)` of Theorem 4.3 and the ancestors `W_L(Q)` (`06:29`)

For a pair `i = (z, z')` and a cell `y` of `I'_i`, the ancestor `W_L(Q_y)` is `z + □_L`; and the average over the
pairs and the cells is the average over `𝒞_n(□_{m-2})`.
-/

public section

open Homogenization
open AnomalousScaling

namespace IntermittentField

variable {d : ℕ} {n L' L m : ℤ}

/-- The cells of a pair `i` lie in the cube `I_z`: `y - z ∈ 𝒞_n(□_{L-2})`. -/
theorem gndesc_pair_sub_mem (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (y : pairCells d n L' i.1) : (y : Fin d → ℤ) - i.1.1 ∈ cellIndex d n (L - 2) :=
  sub_mem_cellIndex (by omega) y.2 i.2.2

/-- For a cell `y` of the pair `i = (z, z')`, `W_L(Q_y) = 3^n z + □_L`. -/
theorem gndesc_descentCentre_pair (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (y : pairCells d n L' i.1) : descentCentre n L (y : Fin d → ℤ) = latticePt n i.1.1 := by
  have := gndesc_descentCentre_add (n := n) (s := L) (by omega) (z := i.1.1) (r := (y : Fin d → ℤ) - i.1.1)
    i.2.1.1 (gndesc_pair_sub_mem hs i y)
  rwa [add_sub_cancel] at this

/-- The cells of the pairs lie in `𝒞_n(□_{m-2})`. -/
theorem gndesc_pair_mem (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (y : pairCells d n L' i.1) : (y : Fin d → ℤ) ∈ cellIndex d n (m - 2) := by
  simpa using sub_mem_cellIndex (x := 0) (by omega) (gndesc_pair_sub_mem hs i y)
    (by simpa using i.2.1 : i.1.1 - 0 ∈ subcubeIndex d n (L - 2) (m - 2))

/-- The average over the pairs and their cells is the average over `𝒞_n(□_{m-2})`, with the ancestor
`W_L(Q_y) = 3^n z` of the cell. -/
theorem gndesc_cellAvg_descentCentre_eq (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (Φ : (Fin d → ℝ) → (Fin d → ℤ) → ℝ) :
    cellAvg (cellIndex d n (m - 2)) (fun y ↦ Φ (descentCentre n L y) y) =
      pairCellAvg (fun (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) ↦
        Φ (latticePt n i.1.1) y) := by
  rw [← Proof.pairCellAvg_reindex hs (fun y : cellIndex d n (m - 2) ↦ Φ (descentCentre n L y) y)]
  simp only [Proof.pairCellEquiv_apply_val, gndesc_descentCentre_pair hs]

end IntermittentField
