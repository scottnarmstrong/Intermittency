module

public import AnomalousScaling.Fresh.Fresh.Geometry
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Besov

/-! # Cubes used to localize fresh shells

*The intermittent field*, 06-genealogy.tex:186. The localized problem contains the averaging cell
with an interior margin. Only a controlled fraction of other cells can have localized problems
within the shell's range of dependence.
-/

public section

open Homogenization Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField.Variance

variable {d : ℕ}

/-- A fresh-shell comparison cube with scale at most m - 1 and at least n + 2
fits in the outer cube, and contains a ball about every point of the averaging cell. -/
theorem freshShell_local_cube {n m s : ℤ} {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) (hns : n + 2 ≤ s) (hsm : s < m) :
    cube (latticePt n y) n ⊆ cube (latticePt n y) s ∧
      cube (latticePt n y) s ⊆ cube (0 : Vec d) m ∧
      ∀ x ∈ cube (latticePt n y) n,
        euclideanBall x ((3 : ℝ) ^ (s - 1)) ⊆ cube (latticePt n y) s := by
  refine ⟨compare_cube_mono _ (by omega), ?_, fun x hx ↦
    Fresh.euclideanBall_subset_cube_of_mem_inner (compare_cube_mono _ (by omega) hx)⟩
  have hc : ∀ i, |latticePt n y i| < (3 : ℝ) ^ (m - 2) / 2 :=
    compare_mem_originCube.1 (show latticePt n y ∈ openCubeSet (originCube d (m - 2)) from hy)
  have h3 : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) _
  have hs : (3 : ℝ) ^ s ≤ (3 : ℝ) ^ m / 3 := by
    refine (zpow_le_zpow_right₀ (by norm_num) (show s ≤ m - 1 by omega)).trans_eq ?_
    rw [zpow_sub₀ (by norm_num), zpow_one]
  intro x hx
  rw [compare_mem_cube] at hx ⊢
  intro i
  have hi := (abs_sub_le (x i) (latticePt n y i) 0).trans_lt
    (add_lt_add (hx i) (by simpa only [sub_zero] using hc i))
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num] at hi
  simpa only [Pi.zero_apply, sub_zero] using
    hi.trans_le (by linarith only [hs, h3])

/-- Coordinate separation by more than D times the side of the comparison
cube implies shell-range separation of the two comparison cubes. -/
theorem freshShell_range_le_of_not_near {n k s : ℤ} (hns : n ≤ s) (hks : k ≤ s)
    {D : ℕ} (hD : 1 + Real.sqrt d ≤ D) {y z : Fin d → ℤ}
    (hfar : ¬ ∀ i, |z i - y i| ≤ (D : ℤ) * 3 ^ (s - n).toNat)
    {x x' : Vec d} (hx : x ∈ cube (latticePt n y) s) (hx' : x' ∈ cube (latticePt n z) s) :
    Real.sqrt d * (3 : ℝ) ^ k ≤ vecNorm (x - x') := by
  push Not at hfar
  obtain ⟨i, hi⟩ := hfar
  have hz : (3 : ℝ) ^ (s - n).toNat = (3 : ℝ) ^ s / (3 : ℝ) ^ n := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hns), zpow_sub₀ (by norm_num)]
  have hi' : (D : ℝ) * (3 : ℝ) ^ (s - n).toNat < |(z i : ℝ) - (y i : ℝ)| := by
    exact_mod_cast hi
  have hdist : (D : ℝ) * (3 : ℝ) ^ s < |latticePt n z i - latticePt n y i| := by
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) n)]
    rw [hz] at hi'
    rw [← mul_div_assoc, div_lt_iff₀ (zpow_pos (by norm_num : (0 : ℝ) < 3) n)] at hi'
    simpa only [mul_comm (|((z i : ℝ) - (y i : ℝ))|)] using hi'
  have h₁ := compare_mem_cube.1 hx i
  have h₂ := compare_mem_cube.1 hx' i
  have ht := (abs_sub_le (latticePt n z i) (x' i) (latticePt n y i)).trans
    (add_le_add_right (abs_sub_le (x' i) (x i) (latticePt n y i)) _)
  rw [abs_sub_comm (latticePt n z i) (x' i), abs_sub_comm (x' i) (x i)] at ht
  have hmul := mul_le_mul_of_nonneg_right hD (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s)
  calc
    _ ≤ Real.sqrt d * (3 : ℝ) ^ s := mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by norm_num) hks) (Real.sqrt_nonneg _)
    _ ≤ |x i - x' i| := by nlinarith only [ht, h₁, h₂, hmul, hdist]
    _ ≤ vecNorm (x - x') := by simpa only [Pi.sub_apply] using compare_abs_le_vecNorm (x - x') i

/-- The factor 3^(d(l - n)) counts the cells of scale n in the cube of scale l. -/
theorem freshShell_card_cells {n l : ℤ} (hnl : n ≤ l) :
    (Nat.card (cellIndex d n l) : ℝ) = ((3 : ℝ) ^ (l - n)) ^ d := by
  change ((cellIndex d n l).ncard : ℝ) = _
  rw [ncard_cellIndex_eq hnl, descendantsAtScale_eq_descendantsAtDepth _ (by exact hnl),
    descendantsAtDepth_card]
  change (↑(((3 : ℕ) ^ d) ^ (l - n).toNat) : ℝ) = _
  rw [show (3 : ℝ) ^ (l - n) = (3 : ℝ) ^ (l - n).toNat by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hnl)]]
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm]

/-- The number of neighboring centers in the coordinate window of radius
D times the side at scale s, divided by the number of cells, has order
3^(d(s - l)) in a cube of scale l. -/
theorem freshShell_card_neighbors_le {n l s : ℤ} (hnl : n ≤ l) (hns : n ≤ s)
    (D : ℕ) (y : Fin d → ℤ) :
    (Nat.card {z : cellIndex d n l //
        ∀ i, |(z : Fin d → ℤ) i - y i| ≤ (D : ℤ) * 3 ^ (s - n).toNat} : ℝ) ≤
      (Nat.card (cellIndex d n l) : ℝ) * (2 * (D : ℝ) + 1) ^ d * ((3 : ℝ) ^ (s - l)) ^ d := by
  classical
  let R : ℕ := D * 3 ^ (s - n).toNat
  let S := Fintype.piFinset (fun i : Fin d ↦ Finset.Icc (y i - (R : ℤ)) (y i + R))
  have hcard : S.card = (2 * R + 1) ^ d := by
    have hc (i : Fin d) : (Finset.Icc (y i - (R : ℤ)) (y i + R)).card = 2 * R + 1 := by
      rw [Int.card_Icc, show y i + R + 1 - (y i - R) = ((2 * R + 1 : ℕ) : ℤ) by
        push_cast
        ring, Int.toNat_natCast]
    simp only [S, Fintype.card_piFinset, hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let e (z : {z : cellIndex d n l //
      ∀ i, |(z : Fin d → ℤ) i - y i| ≤ (D : ℤ) * 3 ^ (s - n).toNat}) : S :=
    ⟨z.val.val, Fintype.mem_piFinset.2 fun i ↦ by
      have hz := abs_le.1 (z.property i)
      have hR : (R : ℤ) = D * 3 ^ (s - n).toNat := by simp [R]
      have h₁ := hz.1
      have h₂ := hz.2
      exact Finset.mem_Icc.2 ⟨by linarith only [h₁, hR], by linarith only [h₂, hR]⟩⟩
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : S ↦ w.val) hab
  have hh := Nat.card_le_card_of_injective e he
  have hS : Nat.card S = (2 * R + 1) ^ d := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcard]
  rw [hS] at hh
  have h3 : (3 : ℝ) ^ (s - n) = (3 : ℝ) ^ (l - n) * (3 : ℝ) ^ (s - l) := by
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  calc
    _ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hh
    _ ≤ (((2 * (D : ℝ) + 1) * (3 : ℝ) ^ (s - n)) ^ d) := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast [R]
      rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hns)]
      have hp := one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 3) (sub_nonneg.mpr hns)
      linarith only [hp]
    _ = _ := by rw [freshShell_card_cells hnl, h3]; simp only [mul_pow]; ring

end IntermittentField.Variance
