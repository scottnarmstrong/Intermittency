module

public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
import IntermittentField.Genealogy.Split.Start.Geom

/-! # The scales of the super-blocks

Source: `sections/14b-one.tex:352-356`, `:473-478`. A super-block consists of `M` blocks of length
`H = b + g + 3`, after a shift `r`. The buffer keeps the last `s₁` blocks free, and the blocks `j ∈ J_t` are
those at least `s₁` blocks after the start and `2 s₁` blocks before the end. -/

public section

open Homogenization AnomalousScaling IntermittentField

namespace ScalarMultifractal.One.Diff.Core

/-- The numbers `b`, `g` (the block), `M` (the blocks of a super-block), `s₁` (the buffer) and `r` (the shift). -/
structure BlockGrid where
  /-- the range of the scales of the test (T1) -/
  b : ℕ
  /-- the gap of the block -/
  g : ℕ
  /-- the number of blocks of a super-block -/
  M : ℕ
  /-- the number of blocks of the buffer -/
  s₁ : ℕ
  /-- the shift -/
  r : ℕ

namespace BlockGrid

variable (G : BlockGrid)

/-- The length `H = b + g + 3` of a block. -/
@[expose] def H : ℕ := G.b + G.g + 3

/-- The scale `ℓ_t = -r - t M H`. -/
@[expose] def top (t : ℕ) : ℤ := -G.r - t * G.M * G.H

/-- The scale `n_t = -2 - r - (t+1) M H + s₁ H` of the buffer cell `Q^{(t)}_buf`. -/
@[expose] def buf (t : ℕ) : ℤ := -2 - G.r - (t + 1) * G.M * G.H + G.s₁ * G.H

/-- The scale `r_j = -2 - r - j H - B`, `B = b + 2 + g`, of the cell `Q_j`. -/
@[expose] def test (j : ℕ) : ℤ := -2 - G.r - j * G.H - (G.b + 2 + G.g)

/-- The blocks `J_t = ℤ ∩ [t M + s₁, (t+1) M - 2 s₁)`. -/
@[expose] def blocks (t : ℕ) : Finset ℕ := Finset.Ico (t * G.M + G.s₁) ((t + 1) * G.M - 2 * G.s₁)

/-- The marked scales `𝒯_t = {r_j - 1 : j ∈ J_t}`. -/
@[expose] def marks (t : ℕ) : Finset ℤ := (G.blocks t).image fun j ↦ G.test j - 1

/-- The scales `[r_j + 2, r_j + 2 + b]` of the test (T1) of the block `j`. -/
@[expose] def scales (j : ℕ) : Set ℤ := Set.Icc (G.test j + 2) (G.test j + 2 + G.b)

theorem card_blocks (t : ℕ) : (G.blocks t).card = G.M - 3 * G.s₁ := by
  rw [blocks, Nat.card_Ico, add_one_mul]
  lia

/-- (e.dif0.range), the lower bound. -/
theorem buf_le_test {t j : ℕ} (hj : j ∈ G.blocks t) : G.buf t + G.s₁ * G.H + 1 ≤ G.test j := by
  have h1 := (Finset.mem_Ico.1 hj).2
  have h2 : j + 1 + 2 * G.s₁ ≤ (t + 1) * G.M := by lia
  have h3 := Nat.mul_le_mul_right G.H h2
  zify at h3
  have h4 : (G.H : ℤ) = G.b + G.g + 3 := by simp [H]
  rw [buf, test]
  linarith

/-- (e.dif0.range), the upper bound. -/
theorem test_le_top {t j : ℕ} (hj : j ∈ G.blocks t) :
    G.test j + 2 + G.b + G.g + 2 + G.s₁ * G.H ≤ G.top t := by
  have h3 := Nat.mul_le_mul_right G.H (Finset.mem_Ico.1 hj).1
  zify at h3
  rw [top, test]
  linarith

/-- The scales of different blocks: `r_i ≥ r_j + H` for `i < j`. -/
theorem test_add_le {i j : ℕ} (h : i < j) : G.test j + G.b + G.g + 3 ≤ G.test i := by
  have h3 := Nat.mul_le_mul_right G.H (show i + 1 ≤ j from h)
  zify at h3
  have h4 : (G.H : ℤ) = G.b + G.g + 3 := by simp [H]
  rw [test, test]
  linarith

/-- The buffer cell and the top scale of successive super-blocks. -/
theorem top_succ (t : ℕ) : G.top (t + 1) = G.buf t + 2 - G.s₁ * G.H := by
  rw [top, buf]; push_cast; ring

theorem top_strictAnti (hM : 0 < G.M) : StrictAnti G.top := by
  refine strictAnti_nat_of_succ_lt fun t ↦ ?_
  have h : (0 : ℤ) < G.M * G.H := by exact_mod_cast Nat.mul_pos hM (by simp [H])
  rw [top, top]; push_cast; linarith

theorem buf_injective (hM : 0 < G.M) : Function.Injective G.buf := fun s t h ↦ by
  have h1 := G.top_succ s
  rw [h, ← G.top_succ t] at h1
  exact Nat.succ_injective ((G.top_strictAnti hM).injective h1)

end BlockGrid

/-- The centre of the cell of scale `n` which contains `x`. -/
@[expose] noncomputable def cellCentre {d : ℕ} (n : ℤ) (x : Vec d) : Vec d := latticePt n (cellOf n x)

theorem cellCentre_cellCentre {d : ℕ} {n m : ℤ} (h : n ≤ m) (x : Vec d) :
    cellCentre m (cellCentre n x) = cellCentre m x := by
  rw [cellCentre, cellCentre, gnsplit_cellOf_cellOf h, cellCentre]

end ScalarMultifractal.One.Diff.Core
