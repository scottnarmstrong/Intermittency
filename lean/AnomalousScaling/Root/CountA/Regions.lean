module

public import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Defs.Rotation
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Mathlib.Tactic.Linarith

/-!
# Parent and child count regions

The geometric inclusions in `sections/07-root.tex:361–367,409–415`.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Root

private theorem countA_norm_mem_cube {d : ℕ} {x y : Vec d} {l : ℤ} (hy : y ∈ cube x l) :
    vecNorm (y - x) ≤ Real.sqrt d * ((3 : ℝ) ^ l / 2) := by
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hy
  exact Provider.Stream.vecNorm_le_of_mem_openCubeSet_originCube hy

/-- The child cube lies inside the parent. Under the gap bound its local
region lies inside the parent's radius-one neighborhood. -/
theorem Window.countA_child_nbhd_subset {d : ℕ} {V₀ V₁ : Window d}
    (hR : V₀.rot = V₁.rot) (hg : V₁.scale + 1 ≤ V₀.scale)
    (hy : V₁.centre ∈ cube V₀.centre (V₀.scale - 2))
    (hlarge : rhoC d + 3 ≤ (3 : ℝ) ^ (V₀.scale - V₁.scale)) :
    V₁.carrier ⊆ V₀.carrier ∧ V₁.nbhd (rhoC d + 3) ⊆ V₀.nbhd 1 := by
  have hc : cube V₁.centre V₁.scale ⊆ cube V₀.centre V₀.scale := by
    intro x hx
    rw [mem_cube_iff_norm_sub_lt] at hy hx ⊢
    have h₁ : (3 : ℝ) ^ V₁.scale ≤ (3 : ℝ) ^ (V₀.scale - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h₂ : (3 : ℝ) ^ (V₀.scale - 2) ≤ (3 : ℝ) ^ (V₀.scale - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h₃ : (3 : ℝ) ^ V₀.scale = (3 : ℝ) ^ (V₀.scale - 1) * 3 := by
      nth_rw 1 [show V₀.scale = V₀.scale - 1 + 1 by omega]
      rw [zpow_add_one₀ three_ne_zero]
    have htri := norm_sub_le_norm_sub_add_norm_sub x V₁.centre V₀.centre
    linarith only [hx, hy, h₁, h₂, h₃, htri, zpow_pos (three_pos : (0 : ℝ) < 3) (V₀.scale - 1)]
  have hs : V₁.carrier ⊆ V₀.carrier := by
    unfold Window.carrier rotCube
    rw [hR]
    exact Set.image_mono hc
  refine ⟨hs, fun x ⟨w, hw, hx⟩ ↦ ⟨w, hs hw, hx.trans_le ?_⟩⟩
  have hm := mul_le_mul_of_nonneg_right hlarge
    (mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (zpow_nonneg zero_le_three V₁.scale))
  have he : (3 : ℝ) ^ (V₀.scale - V₁.scale) * (3 : ℝ) ^ V₁.scale = (3 : ℝ) ^ V₀.scale := by
    rw [← zpow_add₀ three_ne_zero, sub_add_cancel]
  calc
    _ ≤ (3 : ℝ) ^ (V₀.scale - V₁.scale) * (Real.sqrt d * (3 : ℝ) ^ V₁.scale) := by
      simpa only [mul_assoc] using hm
    _ = _ := by rw [← mul_assoc, mul_comm ((3 : ℝ) ^ (V₀.scale - V₁.scale)), mul_assoc, he, one_mul]

/-- A fixed enlargement in scale suffices to cover the parent's path region,
in either physical or pulled-back coordinates. -/
theorem exists_countA_parent_cover (d : ℕ) :
    ∃ K : ℕ, ∀ V : Window d,
      V.nbhd (rhoC d + 1) ⊆ cube (matVecMul (V.rot : Mat d) V.centre) (V.scale + K) ∧
      matVecMul (V.rot : Mat d) ⁻¹' V.nbhd (rhoC d + 1) ⊆ cube V.centre (V.scale + K) := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((rhoC d + 2) * Real.sqrt d * 2)
    (by norm_num : (1 : ℝ) < 3)
  refine ⟨K, fun V ↦ ?_⟩
  have hrad : (rhoC d + 2) * Real.sqrt d * (3 : ℝ) ^ V.scale ≤ (3 : ℝ) ^ (V.scale + K) / 2 := by
    rw [zpow_add₀ three_ne_zero, zpow_natCast]
    have := mul_le_mul_of_nonneg_right hK.le (zpow_nonneg zero_le_three V.scale)
    linarith only [this]
  have hbound {x : Vec d} (hx : x ∈ V.nbhd (rhoC d + 1)) :
      vecNorm (x - matVecMul (V.rot : Mat d) V.centre) < (3 : ℝ) ^ (V.scale + K) / 2 := by
    obtain ⟨_, ⟨w, hw, rfl⟩, hdist⟩ := hx
    have hw' : vecNorm (matVecMul (V.rot : Mat d) w -
        matVecMul (V.rot : Mat d) V.centre) ≤ Real.sqrt d * ((3 : ℝ) ^ V.scale / 2) := by
      rw [AnomalousScaling.Root.rootVecNorm_rot V.rot.2]
      exact countA_norm_mem_cube hw
    have h := (AnomalousScaling.Root.rootVecNorm_sub_le x _ _).trans_lt (add_lt_add_of_lt_of_le hdist hw')
    have hz : 0 ≤ Real.sqrt d * (3 : ℝ) ^ V.scale := by positivity
    linarith only [h, hz, hrad]
  · constructor
    · intro x hx
      rw [mem_cube_iff_norm_sub_lt]
      exact (ShellField.norm_vec_le_vecNorm _).trans_lt (hbound hx)
    · intro x hx
      rw [mem_cube_iff_norm_sub_lt]
      have h := hbound hx
      rw [AnomalousScaling.Root.rootVecNorm_rot V.rot.2] at h
      exact (ShellField.norm_vec_le_vecNorm _).trans_lt h

end AnomalousScaling.Root
