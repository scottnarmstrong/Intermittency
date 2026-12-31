module

public import ScalarMultifractal.Levels.Surfaces.Geometry
import IntermittentField.Exponents.Dimension.Cells

/-!
# The cells near different surfaces

Source: `sections/07-levels.tex:103, 118` (proof of Proposition 7.5, Steps 3 and 4). The radii of the surfaces differ
by at least `2000 d 3^l̄`, so the regions near different surfaces read by the tests are at distance at least
`√d 3^l̄`. A surface is near at most `(432000 d (m+1)^7)^d` cells of scale `v`.
-/

public section

open Homogenization AnomalousScaling
open ScalarMultifractal.Levels.Surfaces

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- The radii of two surfaces differ by at least `2000 d 3^l̄`. -/
theorem le_abs_surfaceRadius_sub (hd : 1 ≤ d) (m : ℕ) {i j : ℕ} (hij : i ≠ j) :
    2000 * d * (3 : ℝ) ^ testCutoff d m ≤ |surfaceRadius m i - surfaceRadius m j| := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : surfaceRadius m i - surfaceRadius m j = ((i : ℝ) - j) * ((3 : ℝ) ^ (-(m : ℤ)) / (m + 1)) := by
    unfold surfaceRadius
    ring
  have h2 : 2000 * d * (3 : ℝ) ^ testCutoff d m ≤ (3 : ℝ) ^ (-(m : ℤ)) / (m + 1) := by
    rw [le_div_iff₀ hm]
    exact (by ring : _ = _).trans_le (zpow_testCutoff_le hd m)
  have h3 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hij))
    exact_mod_cast this
  rw [h1, abs_mul, abs_of_pos (by positivity : 0 < (3 : ℝ) ^ (-(m : ℤ)) / (m + 1))]
  exact h2.trans (le_mul_of_one_le_left (by positivity) h3)

/-- The indices of the grid cells of scale `v` whose centres are at distance at most `10 · 3^v` from `Σ_j`. They contain the
candidate cells of `Σ_j` and the cells in their neighbourhoods. -/
@[expose] noncomputable def nearCells (c : Vec d) (m j : ℕ) : Set (Fin d → ℤ) :=
  {z | |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ 10 * (3 : ℝ) ^ boxScale d m}

theorem mem_nearCells_iff {c : Vec d} {m j : ℕ} {z : Fin d → ℤ} : z ∈ nearCells c m j ↔
    |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ 10 * (3 : ℝ) ^ boxScale d m := Iff.rfl

/-- Points close to cells near different surfaces are far apart. -/
theorem le_norm_sub_of_nearCells (hd : 1 ≤ d) {c : Vec d} {m i j : ℕ} (hij : i ≠ j) {z z' : Fin d → ℤ}
    (hz : z ∈ nearCells c m i) (hz' : z' ∈ nearCells c m j) {x x' : Vec d} {r r' : ℝ}
    (hx : ‖x - latticePt (boxScale d m) z‖ ≤ r) (hx' : ‖x' - latticePt (boxScale d m) z'‖ ≤ r') :
    2000 * d * (3 : ℝ) ^ testCutoff d m - 20 * (3 : ℝ) ^ boxScale d m - r - r' ≤ ‖x - x'‖ := by
  have h1 := le_abs_surfaceRadius_sub hd m hij
  have h2 := abs_le.1 (mem_nearCells_iff.1 hz)
  have h3 := abs_le.1 (mem_nearCells_iff.1 hz')
  have h4 := abs_le.1 ((abs_norm_sub_norm_le (latticePt (boxScale d m) z - c) (latticePt (boxScale d m) z' - c)).trans_eq
    (by rw [sub_sub_sub_cancel_right]))
  have h5 : ‖latticePt (boxScale d m) z - latticePt (boxScale d m) z'‖ ≤ r + ‖x - x'‖ + r' := by
    have e : latticePt (boxScale d m) z - latticePt (boxScale d m) z' =
        -(x - latticePt (boxScale d m) z) + (x - x') + (x' - latticePt (boxScale d m) z') := by abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) hx')
    rwa [norm_neg]
  rcases abs_cases (surfaceRadius m i - surfaceRadius m j) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at h1 <;>
    linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- There are at most `(C_d (m+1)⁷)^d` cells near a surface. -/
theorem exists_finset_nearCells (hd : 1 ≤ d) (c : Vec d) {m j : ℕ} (hj : j ≤ m) :
    ∃ F : Finset (Fin d → ℤ), (∀ z, z ∈ F ↔ z ∈ nearCells c m j) ∧
      (F.card : ℝ) ≤ (432000 * d * ((m : ℝ) + 1) ^ 7) ^ d := by
  classical
  have h3 : (0 : ℝ) < (3 : ℝ) ^ boxScale d m := by positivity
  have h4 := zpow_boxScale_le_cell hd m
  obtain ⟨F, hF, hcard⟩ := exists_finset_latticePt c (boxScale d m) (s := 8 * (3 : ℝ) ^ (-(m : ℤ))) (by linarith)
  refine ⟨F.filter (· ∈ nearCells c m j), fun z ↦ ?_, ?_⟩
  · rw [Finset.mem_filter, and_iff_right_iff_imp]
    intro hz
    refine hF z ?_
    linarith [(abs_le.1 (mem_nearCells_iff.1 hz)).2, surfaceRadius_le hj]
  · refine le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hcard.trans ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [← mul_assoc, mul_div_assoc, ← zpow_sub₀ (by norm_num)]
    linarith [zpow_neg_sub_boxScale_le hd m]

end ScalarMultifractal.Levels.OneParent
