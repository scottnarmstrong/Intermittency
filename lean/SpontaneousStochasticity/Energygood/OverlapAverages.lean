module

public import SpontaneousStochasticity.Energygood.OverlapGeometry
public import Homogenization.Multiscale.NormalizedNorms
public import Homogenization.Besov.Basic
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Basic

/-! # Averaging an aligned overlap subpartition over its centers -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization
open scoped BigOperators

private theorem overlap_translated_cube_sum_le {d : ℕ} (Q : TriadicCube d) (j l : ℕ)
    (g : TriadicCube d → ℝ) (hg : ∀ R, 0 ≤ g R) :
    (∑ S ∈ ScalarOverlap.centersAtDepth Q j,
      ∑ R ∈ descendantsAtDepth (originCube d (S.scale + 1)) (l + 1),
        g (translateCube (fun i => (3 : ℤ) ^ l * S.index i) R)) ≤
      (3 : ℝ) ^ d * ∑ T ∈ descendantsAtDepth Q (j + 1 + l), g T := by
  classical
  let D := ScalarOverlap.centersAtDepth Q j
  let E := descendantsAtDepth Q (j + 1 + l)
  let R (S : TriadicCube d) := descendantsAtDepth (originCube d (S.scale + 1)) (l + 1)
  let f (S : TriadicCube d) := translateCube (fun i => (3 : ℤ) ^ l * S.index i)
  let B (S : TriadicCube d) := (R S).image (f S)
  have hB (S : TriadicCube d) (hS : S ∈ D) : B S ⊆ E := by
    intro T hT
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    exact (block_overlap_descendant_translates l hS hU).1
  have hcube (S : TriadicCube d) (hS : S ∈ D) (T : TriadicCube d) (hT : T ∈ B S) :
      cubeSet T ⊆ ScalarOverlap.cubeSet S := by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    have H := (block_overlap_descendant_translates l hS hU).2
    change cubeSet (f S U) = _ at H
    rw [H, block_overlap_cubeSet_eq_translate]
    intro x hx
    rw [mem_translateSet_iff_sub_mem] at hx ⊢
    exact cubeSet_subset_of_mem_descendantsAtDepth hU hx
  have hcount (T : TriadicCube d) : (D.filter (fun S => T ∈ B S)).card ≤ 3 ^ d := by
    obtain ⟨x, hx⟩ := (Homogenization.Book.Ch02.openCubeSet_nonempty T).mono
      (openCubeSet_subset_cubeSet T)
    refine (Finset.card_le_card (t := D.filter (fun S => x ∈ ScalarOverlap.cubeSet S)) ?_).trans
      (Gagliardo.card_centersAtDepth_filter_mem_le Q j x)
    intro S hS
    obtain ⟨hS, hT⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨hS, hcube S hS T hT hx⟩
  have hsum (S : TriadicCube d) (hS : S ∈ D) :
      (∑ T ∈ B S, g T) = ∑ T ∈ E, if T ∈ B S then g T else 0 := by
    have he : E.filter (fun T => T ∈ B S) = B S :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (hB S hS))
    rw [← Finset.sum_filter, he]
  calc
    _ = ∑ S ∈ D, ∑ T ∈ B S, g T := by
      apply Finset.sum_congr rfl
      intro S _
      exact (Finset.sum_image (Homogenization.Book.Ch02.translateCube_injective _).injOn).symm
    _ = ∑ S ∈ D, ∑ T ∈ E, if T ∈ B S then g T else 0 := Finset.sum_congr rfl hsum
    _ = ∑ T ∈ E, ∑ S ∈ D, if T ∈ B S then g T else 0 := Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro T _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount T) (hg T)

/-- Bounded overlap controls the average of each aligned fine-scale
grid by its average over the full original parent. -/
theorem block_overlap_descendants_average_le {d : ℕ} (Q : TriadicCube d) (j l : ℕ)
    (g : TriadicCube d → ℝ) (hg : ∀ R, 0 ≤ g R) :
    ScalarOverlap.centersAverage Q j (fun S =>
      descendantsAverage (originCube d (S.scale + 1)) (l + 1)
        (fun R => g (translateCube (fun i => (3 : ℤ) ^ l * S.index i) R))) ≤
      (3 : ℝ) ^ d * descendantsAverage Q (j + 1 + l) g := by
  let D := ScalarOverlap.centersAtDepth Q j
  let N := ((3 : ℝ) ^ d) ^ (l + 1)
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < (D.card : ℝ) := by
    exact_mod_cast ScalarOverlap.centersAtDepth_card_pos Q j
  have hD' : ((3 : ℝ) ^ d) ^ j ≤ (D.card : ℝ) := by
    have h := ScalarOverlap.descendantsAtDepth_card_le_centersAtDepth_card Q j
    rw [descendantsAtDepth_card] at h
    exact_mod_cast h
  have hE : ((descendantsAtDepth Q (j + 1 + l)).card : ℝ) =
      ((3 : ℝ) ^ d) ^ j * N := by
    rw [descendantsAtDepth_card]
    push_cast
    rw [show j + 1 + l = j + (l + 1) by omega, pow_add]
  have hi : ((D.card : ℝ) * N)⁻¹ ≤ ((descendantsAtDepth Q (j + 1 + l)).card : ℝ)⁻¹ := by
    rw [hE]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hD' hN.le)
  unfold ScalarOverlap.centersAverage descendantsAverage
  simp only [descendantsAtDepth_card (originCube d (_ + 1)), Nat.cast_pow, Nat.cast_ofNat]
  change ((D.card : ℝ)⁻¹ * ∑ S ∈ D, N⁻¹ * _) ≤ _
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv]
  refine (mul_le_mul_of_nonneg_left (overlap_translated_cube_sum_le Q j l g hg)
    (inv_nonneg.mpr (mul_nonneg hD.le hN.le))).trans ?_
  rw [mul_left_comm]
  gcongr
  exact Finset.sum_nonneg fun _ _ => hg _

end SpontaneousStochasticity.Energygood
