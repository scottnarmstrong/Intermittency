module

public import QuenchedIntermittency.Frozen.Defs.roughestCell
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Cells.Bound
import IntermittentField.Variance.Main.Cells

/-! # Maximum and spatial mean on the central ninth

Finite-cell estimates used in Theorem 3.15(a) and in its secant bound.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

private theorem roughestCell_rescale (N : ℤ) (hN : 2 ≤ N) (ξ : Vec d)
    (hξ : vecNorm ξ = 1) (ω : ℤ → ShellField d) :
    (3 : ℝ) ^ N * roughestCell N hN ξ hξ ω =
      ⨆ y : cellIndex d (-N) (-2),
        vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ) := by
  rw [roughestCell, ← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]

/-- At depth `k + 2` the mean of the powers is at most the maximum raised to
the same power, and at least that quantity divided by the number of cells. -/
theorem qirough_cell_moment_bounds (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (ξ : Vec d)
    (hξ : vecNorm ξ = 1) (ω : ℤ → ShellField d) :
    let N := (k : ℤ) + 2
    let B := (3 : ℝ) ^ N * roughestCell N (by omega) ξ hξ ω
    let X := inviscidSpatialAvg p 0 (-N) (by omega) ξ ω
    0 ≤ B ∧ B ^ p / ((3 : ℝ) ^ (d * k)) ≤ X ∧ X ≤ B ^ p := by
  classical
  intro N B X
  let S := cellIndex d (-N) (-2)
  have hS : S.Finite := finite_cellIndex d _ _
  let : Fintype S := hS.fintype
  have hcard : Fintype.card S = 3 ^ (d * k) := by
    rw [← Nat.card_eq_fintype_card]
    change S.ncard = _
    rw [TwoLevel.ncard_cellIndex_eq_pow (show -N ≤ -2 by dsimp [N]; omega)]
    congr 2
    dsimp [N]
    omega
  have : Nonempty S := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  let w (y : S) := vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ)
  have hw (y : S) : 0 ≤ w y := vecNorm_nonneg _
  have hB : B = ⨆ y : S, w y := roughestCell_rescale N (by dsimp [N]; omega) ξ hξ ω
  obtain ⟨y, hy⟩ : ∃ y : S, w y = ⨆ z : S, w z := exists_eq_ciSup_of_finite
  have hmax : w y = B := hy.trans hB.symm
  have hB0 : 0 ≤ B := hmax ▸ hw y
  refine ⟨hB0, ?_, ?_⟩
  · change B ^ p / _ ≤ cellAvg S (fun z ↦ w z ^ p)
    rw [crvar2_cellAvg_eq, hcard, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_inv_mul, ← hmax]
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := fun z : S ↦ w z ^ p)
        (fun z _ ↦ Real.rpow_nonneg (hw z) _) (Finset.mem_univ y)) (by positivity)
  · change cellAvg S (fun z ↦ w z ^ p) ≤ B ^ p
    refine ivcells_cellAvg_le (Real.rpow_nonneg hB0 _) fun z ↦ Real.rpow_le_rpow (hw z) ?_ hp
    rw [hB]
    exact le_ciSup (Set.finite_range w).bddAbove z

/-- The order-`P` spatial mean is bounded by the order-`t` mean times the
maximum to the power `P - t`. -/
theorem qirough_cell_moment_secant (k : ℕ) {t P : ℝ} (ht : 0 < t) (htP : t ≤ P)
    (ξ : Vec d) (hξ : vecNorm ξ = 1) (ω : ℤ → ShellField d) :
    let N := (k : ℤ) + 2
    let B := (3 : ℝ) ^ N * roughestCell N (by omega) ξ hξ ω
    inviscidSpatialAvg P 0 (-N) (by omega) ξ ω ≤
      B ^ (P - t) * inviscidSpatialAvg t 0 (-N) (by omega) ξ ω := by
  classical
  intro N B
  let S := cellIndex d (-N) (-2)
  have hS : S.Finite := finite_cellIndex d _ _
  let : Finite S := hS.to_subtype
  let w (y : S) := vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ)
  have hB : B = ⨆ y : S, w y := roughestCell_rescale N (by dsimp [N]; omega) ξ hξ ω
  change cellAvg S (fun y ↦ w y ^ P) ≤ B ^ (P - t) * cellAvg S (fun y ↦ w y ^ t)
  rw [← gndesc_cellAvg_const_mul hS]
  refine gndesc_cellAvg_mono hS fun y ↦ ?_
  have hw : 0 ≤ w y := vecNorm_nonneg _
  have hwy : w y ≤ B := hB ▸ le_ciSup (Set.finite_range w).bddAbove y
  conv_lhs => rw [show P = (P - t) + t by ring, Real.rpow_add' hw (fun _ ↦ by linarith)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw hwy (sub_nonneg.mpr htP))
    (Real.rpow_nonneg hw _)

end QuenchedIntermittency
