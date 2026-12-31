module

public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Dissipation.Moments.Osc.Ancestors
import IntermittentField.Genealogy.Config.Cells

/-! # Nested cells (Step 4 of Lemma 9.2, `06:86`)

The cell of scale `s` containing the cell `Q` of scale `n ≤ s` which contains `x` is the cell of scale `s`
containing `x`; and a cell of scale `n` of a translate by a lattice point of scale `n' ≥ n` is the translate of a cell. -/

public section

open Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- `round (round a / q) = round (a / q)` for odd `q = 2b + 1`. -/
private theorem gnsplit_round_div (a : ℝ) (b : ℕ) :
    round ((round a : ℝ) / ((2 * b + 1 : ℕ) : ℝ)) = round (a / ((2 * b + 1 : ℕ) : ℝ)) := by
  have hq : (0 : ℝ) < ((2 * b + 1 : ℕ) : ℝ) := by positivity
  have e1 : a / ((2 * b + 1 : ℕ) : ℝ) + 1 / 2 = (a + 1 / 2 + b) / ((2 * b + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  have e2 : (round a : ℝ) / ((2 * b + 1 : ℕ) : ℝ) + 1 / 2 =
      (((round a + b : ℤ) : ℝ) + 1 / 2) / ((2 * b + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  have h1 : round (a / ((2 * b + 1 : ℕ) : ℝ)) = ⌊a / ((2 * b + 1 : ℕ) : ℝ) + 1 / 2⌋ := round_eq _
  have h2 : round ((round a : ℝ) / ((2 * b + 1 : ℕ) : ℝ)) =
      ⌊(round a : ℝ) / ((2 * b + 1 : ℕ) : ℝ) + 1 / 2⌋ := round_eq _
  rw [h1, h2, e1, e2, Int.floor_div_natCast, Int.floor_div_natCast]
  congr 1
  rw [Int.floor_add_natCast, ← round_eq a]
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- The cell of scale `s` containing `Q_n(x)` is the cell of scale `s` containing `x` (`n ≤ s`). -/
theorem gnsplit_cellOf_cellOf {n s : ℤ} (hns : n ≤ s) (x : Vec d) :
    cellOf s (latticePt n (cellOf n x)) = cellOf s x := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 3 ^ (s - n).toNat = 2 * b + 1 := Odd.pow (by decide)
  have h3 : (3 : ℝ) ^ s = 3 ^ n * ((2 * b + 1 : ℕ) : ℝ) := by
    rw [← hb]; push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
    congr 1; ring
  have hn : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  funext i
  simp only [cellOf, latticePt, Pi.smul_apply, smul_eq_mul]
  rw [h3, show (3 : ℝ) ^ n * (round (x i / 3 ^ n) : ℝ) / (3 ^ n * ((2 * b + 1 : ℕ) : ℝ)) =
    (round (x i / 3 ^ n) : ℝ) / ((2 * b + 1 : ℕ) : ℝ) from mul_div_mul_left _ _ hn.ne',
    gnsplit_round_div, show x i / (3 ^ n * ((2 * b + 1 : ℕ) : ℝ)) = x i / 3 ^ n / ((2 * b + 1 : ℕ) : ℝ) by
      rw [div_div]]

/-- The cell of scale `n` of the translate of `y` by the lattice point `3^{n'} w` is the translate of the cell. -/
theorem gnsplit_latticePt_cellOf_add {n n' : ℤ} (hn : n ≤ n') (w : Fin d → ℤ) (y : Vec d) :
    latticePt n (cellOf n (latticePt n' w + y)) = latticePt n' w + latticePt n (cellOf n y) := by
  rw [gnsplit_cellOf_lattice_add hn]
  have : ((3 ^ (n' - n).toNat : ℤ) • w : Fin d → ℤ) = fun i ↦ (3 : ℤ) ^ (n' - n).toNat * w i := rfl
  rw [this, latticePt_add, osc_latticePt_scale hn]

end IntermittentField
