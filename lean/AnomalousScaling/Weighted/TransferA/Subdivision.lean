module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Root.Near.Family
import AnomalousScaling.Weighted.Defs.Window

/-!
# The families of a window are closed under subdivision

AZ `sections/08-weighted.tex:409,413`: the families `𝒜^◇_w` of the cubes of `𝔈^{◇,s}_w` are closed
under triadic subdivision, for all three flavours.
-/

public section

open Homogenization Homogenization.Book.Ch02
open scoped Pointwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

private theorem transferCube_lattice (j k : ℤ) (hj : j ≤ k) (m z : Fin d → ℤ) :
    ((3 : ℝ) ^ k • fun i ↦ (m i : ℝ)) + ((3 : ℝ) ^ j • fun i ↦ (z i : ℝ)) =
      (3 : ℝ) ^ j • fun i ↦ ((3 ^ (k - j).toNat * m i + z i : ℤ) : ℝ) := by
  have e : (3 : ℝ) ^ k = (3 : ℝ) ^ j * 3 ^ (k - j).toNat := by
    rw [← zpow_natCast (3 : ℝ) (k - j).toNat, ← zpow_add₀ three_ne_zero,
      Int.toNat_of_nonneg (sub_nonneg.2 hj), add_sub_cancel]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
  push_cast
  ring

private theorem transferCube_sub {j k : ℤ} (hj : j ≤ k) {z : Fin d → ℤ} (hz : z ∈ cellIndex d j k)
    (x : Vec d) : cube (x + (3 : ℝ) ^ j • fun i ↦ (z i : ℝ)) j ⊆ cube x k := by
  have h1 : ∀ (y : Vec d) (m : ℤ), rotCube 1 y m = cube y m := fun y m ↦ by
    rw [rotCube, show matVecMul (1 : Mat d) = id from funext Matrix.one_mulVec, Set.image_id]
  have h := subset_of_mem_triadicSubcubes (R := (1 : Mat d)) (x := x) hj ⟨z, hz, rfl⟩
  rwa [h1, h1] at h

/-- The families `𝒜^◇_w` are closed under subdivision, at the level of centres. -/
theorem family_subcube {w : Window d} {F : Flavor} {j k : ℤ} {x : Vec d} (hx : x ∈ w.family F k)
    (hj : j ≤ k) {z : Fin d → ℤ} (hz : z ∈ cellIndex d j k) :
    x + (3 : ℝ) ^ j • (fun i ↦ (z i : ℝ)) ∈ w.family F j := by
  cases F
  case cor =>
    obtain ⟨hk, z₀, hz₀, rfl⟩ := hx
    have h := transferCube_lattice j k hj z₀ z
    refine ⟨hj.trans hk, fun i ↦ 3 ^ (k - j).toNat * z₀ i + z i, ?_, by rw [add_assoc, h]⟩
    have hmem : ((3 : ℝ) ^ k • fun i ↦ (z₀ i : ℝ)) + ((3 : ℝ) ^ j • fun i ↦ (z i : ℝ)) ∈
        cube ((3 : ℝ) ^ k • fun i ↦ (z₀ i : ℝ)) k := Set.vadd_mem_vadd_set hz
    have hsub := transferCube_sub hk hz₀ (0 : Vec d)
    rw [zero_add] at hsub
    have h0 := hsub hmem
    rw [cube, zero_vadd, h] at h0
    exact h0
  all_goals
    obtain ⟨hk, ⟨m, rfl⟩, t, hsub, hnear⟩ := hx
    exact ⟨hj.trans hk, ⟨_, transferCube_lattice j k hj m z⟩, t,
      (transferCube_sub hj hz _).trans hsub, hnear⟩

/-- The families `𝒜^◇_w` are closed under subdivision (`08:413`). For `◇ ∈ {pl, +}` this is
`Window.isSubdivisionClosed`; the case `cor` follows from the one of `+`, applied after a
translation to the cube `R(□_k)` of the window `(R, 0, k)`. -/
theorem isSubdivisionClosed_cubeFamily [NeZero d] (w : Window d) (F : Flavor) :
    IsSubdivisionClosed (w.cubeFamily F) := by
  by_cases hF : F ≠ .cor
  · exact w.isSubdivisionClosed hF
  obtain rfl := not_not.1 hF
  rintro k R' hR' x' ⟨x, hx, hQ⟩ j hj _ ⟨z, hz, rfl⟩
  set R : Mat d := (w.rot : Mat d) with hRdef
  have htr : ∀ (S : Mat d) (u v : Vec d) (m : ℤ),
      rotCube S (u + v) m = matVecMul S u +ᵥ rotCube S v m := fun S u v m ↦ by
    rw [rotCube, rotCube, cube, cube, ← vadd_vadd]
    exact Set.image_vadd_distrib S.mulVecLin u _
  have hneg : ∀ (S : Mat d) (u : Vec d), matVecMul S (-u) = -matVecMul S u := fun S u ↦
    Matrix.mulVec_neg u S
  -- translate the cube to the origin
  set x'' := -matVecMul (matTranspose R') (matVecMul R x) + x' with hx''
  have hshift : ∀ (y : Vec d) (m : ℤ),
      rotCube R' (x' + y) m = matVecMul R x +ᵥ rotCube R' (x'' + y) m := fun y m ↦ by
    rw [hx'', add_assoc, htr R' (-_), hneg, matVecMul_matVecMul_transpose hR', vadd_neg_vadd]
  have he : rotCube R 0 k = rotCube R' x'' k := by
    have h1 := hshift 0 k
    rw [add_zero, add_zero] at h1
    have h2 := htr R x 0 k
    rw [add_zero] at h2
    exact vadd_left_cancel (matVecMul R x) (h2.symm.trans (hQ.trans h1))
  let V₀ : Window d := ⟨w.rot, 0, k, 0, funext fun _ ↦ by simp⟩
  have hzero : ∀ m : ℤ, (0 : Vec d) ∈ cube 0 m := fun m ↦
    rootNear_mem_cube_iff.2 fun _ ↦ by simp [zpow_pos]
  have h0 : (0 : Vec d) ∈ V₀.family .plus k := by
    have hc : ((3 : ℝ) ^ (k + 2) • fun _ : Fin d ↦ ((0 : ℤ) : ℝ)) = 0 := funext fun _ ↦ by simp
    refine ⟨show k ≤ k + 2 by lia, ⟨0, funext fun _ ↦ by simp⟩, 0, ?_⟩
    change cube 0 k ⊆ cube ((3 : ℝ) ^ (k + 2) • fun _ : Fin d ↦ ((0 : ℤ) : ℝ)) (k + 2) ∧
      V₀.IsNear (rotCube R ((3 : ℝ) ^ (k + 2) • fun _ : Fin d ↦ ((0 : ℤ) : ℝ)) (k + 2))
    rw [hc]
    refine ⟨fun p hp ↦ rootNear_mem_cube_iff.2 fun i ↦ (rootNear_mem_cube_iff.1 hp i).trans_le
        (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by lia)) zero_le_two),
      matVecMul R 0, ⟨0, hzero _, rfl⟩, _, V₀.centre_mem_carrier, ?_⟩
    rw [sub_self, show vecNorm (0 : Vec d) = 0 by simp [vecNorm]]
    have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_neZero d)
    have hρ : 0 < rho2 d := by unfold rho2; positivity
    exact mul_pos (mul_pos hρ (Real.sqrt_pos.2 hd)) (zpow_pos three_pos _)
  obtain ⟨y, hy, hyQ⟩ := V₀.isSubdivisionClosed (F := .plus) (by decide) k R' hR' x''
    ⟨0, h0, he⟩ j hj ⟨z, hz, rfl⟩
  change rotCube R y j = rotCube R' (x'' + _) j at hyQ
  obtain ⟨-, ⟨n, rfl⟩, -⟩ := hy
  -- the cube found is a subcube of `R(□_k)`
  have hn : n ∈ cellIndex d j k := by
    have h1 : rotCube R ((3 : ℝ) ^ j • fun i ↦ (n i : ℝ)) j ⊆ rotCube R 0 k := by
      rw [hyQ, he]
      exact subset_of_mem_triadicSubcubes hj ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hqe⟩ := h1 ⟨(3 : ℝ) ^ j • fun i ↦ (n i : ℝ),
      rootNear_mem_cube_iff.2 fun _ ↦ by simp [zpow_pos], rfl⟩
    have hqn := congrArg (matVecMul (matTranspose R)) hqe
    rw [matVecMul_transpose_matVecMul w.rot.2, matVecMul_transpose_matVecMul w.rot.2] at hqn
    rw [hqn, cube, zero_vadd] at hq
    exact hq
  refine ⟨_, family_subcube hx hj hn, ?_⟩
  change rotCube R (x + _) j = rotCube R' (x' + _) j
  rw [htr R, hyQ, hshift]

end AnomalousScaling.Weighted
