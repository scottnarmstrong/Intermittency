module

public import IntermittentField.Inviscid.Coarse.Defs
public import IntermittentField.Frozen.cellOf_eq_of_mem

/-!
# Cells of `𝒞_n(D)` (Lemma 7.2)

The cube `3^n z + □_n` of a cell index `z ∈ cellIndex d n 0` lies in `□_0 = D`, and distinct cells
are disjoint (`cellOf` is a left inverse on each cell, `01-statements.tex:287`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

private theorem ivcoarse_mem_cube_iff (x y : Vec d) (k : ℤ) :
    y ∈ cube x k ↔ ∀ i, -((3 : ℝ) ^ k / 2) < y i - x i ∧ y i - x i < (3 : ℝ) ^ k / 2 := by
  simp only [cube, Set.mem_vadd_set, openCubeSet, originCube, cubeScaleFactor]
  constructor
  · rintro ⟨s, hs, rfl⟩ i
    have := hs i
    simp only [zero_sub, zero_add, Int.cast_zero, Pi.zero_apply] at this
    simp only [vadd_eq_add, Pi.add_apply, add_sub_cancel_left]
    constructor <;> linarith [this.1, this.2]
  · intro h
    refine ⟨y - x, fun i ↦ ?_, by simp⟩
    have := h i
    simp only [Pi.zero_apply, Int.cast_zero, zero_sub, zero_add, Pi.sub_apply]
    constructor <;> linarith [this.1, this.2]

/-- The cube of a cell of `𝒞_n(D)` lies in `D = □_0`. -/
theorem ivcoarse_cube_subset {n : ℤ} (hn : n ≤ 0) {z : Fin d → ℤ} (hz : z ∈ cellIndex d n 0) :
    cube (ivcoarse_centre n z) n ⊆ cube 0 0 := by
  intro y hy
  rw [ivcoarse_mem_cube_iff] at hy ⊢
  have hz' := (ivcoarse_mem_cube_iff 0 (ivcoarse_centre n z) 0).1 (by
    simpa [cellIndex, cube, ivcoarse_centre, Set.mem_vadd_set] using hz)
  have ht : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hN : (3 : ℝ) ^ n * ((3 ^ (-n).toNat : ℤ) : ℝ) = 1 := by
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
    simp
  intro i
  obtain ⟨h1, h2⟩ := hy i
  obtain ⟨h3, h4⟩ := hz' i
  simp only [ivcoarse_centre, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, zpow_zero] at *
  set N : ℤ := 3 ^ (-n).toNat
  have hlt : 2 * z i < N := by
    have : (2 * (z i : ℝ)) < N := by nlinarith
    exact_mod_cast this
  have hle : (2 * (z i : ℝ) + 1) ≤ N := by exact_mod_cast (by omega : 2 * z i + 1 ≤ N)
  have hlt' : -N < 2 * z i := by
    have : -(N : ℝ) < 2 * (z i : ℝ) := by nlinarith
    exact_mod_cast this
  have hle' : (-(N : ℝ)) ≤ 2 * (z i : ℝ) - 1 := by exact_mod_cast (by omega : -N ≤ 2 * z i - 1)
  constructor <;> nlinarith

/-- The cubes of two distinct cells of `𝒞_n(D)` are disjoint. -/
theorem ivcoarse_cube_disjoint (n : ℤ) {z z' : Fin d → ℤ} (h : z ≠ z') :
    Disjoint (cube (ivcoarse_centre n z) n) (cube (ivcoarse_centre n z') n) :=
  Set.disjoint_left.2 fun _ hx hx' ↦
    h ((cellOf_eq_of_mem (n := n) (z := z) hx).symm.trans (cellOf_eq_of_mem (n := n) (z := z') hx'))
end IntermittentField
