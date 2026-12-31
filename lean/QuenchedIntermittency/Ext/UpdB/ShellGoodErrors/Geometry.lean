module

public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.StrictIndex
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Shared.Subdivision
import IntermittentField.Exponents.Quenched.Cells

/-! # The triadic cubes away from a centred cube

Step D5.3 of `sections/13-bshells.tex`: triadic cubes are nested or disjoint, so the triadic subcubes of
`□_r` which do not meet `□_{r - 2L + 1}` lie in a far tile or are tiled by far tiles. -/

public section

open Homogenization
open AnomalousScaling IntermittentField QuenchedIntermittency.ShellTiltLaw
open scoped Pointwise

namespace QuenchedIntermittency.ShellGoodErrors

variable {d : ℕ}

private theorem centre_mem (y : Vec d) (k : ℤ) : y ∈ cube y k :=
  Root.rootNear_mem_cube_iff.2 fun i ↦ by rw [sub_self, abs_zero]; positivity

/-- A triadic cube which meets the centred cube `□_p` of a larger scale lies in it. -/
theorem mem_cellIndex_of_not_disjoint {k p : ℤ} (hk : k ≤ p) {z : Fin d → ℤ}
    (h : ¬Disjoint (cube ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) (cube 0 p)) : z ∈ cellIndex d k p :=
  quenched_cell_meets hk (Set.not_disjoint_iff_nonempty_inter.1 h)

/-- The triadic cube of scale `l` which contains a triadic cube of scale `k ≤ l`. -/
private theorem exists_coarser_cell {k l : ℤ} (hk : k ≤ l) (z : Fin d → ℤ) :
    ∃ t : Fin d → ℤ, ∃ w ∈ cellIndex d k l, ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) =
      ((3 : ℝ) ^ l • fun i ↦ (t i : ℝ)) + (3 : ℝ) ^ k • fun i ↦ (w i : ℝ) := by
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have hp : (3 : ℝ) ^ (k + (n : ℤ)) = 3 ^ k * 3 ^ n := by
    rw [zpow_add₀ three_ne_zero, zpow_natCast]
  obtain ⟨q, hq⟩ : Odd ((3 : ℤ) ^ n) := Odd.pow (by decide)
  have h0 : (0 : ℤ) < 3 ^ n := by positivity
  refine ⟨fun i ↦ (z i + q) / 3 ^ n, fun i ↦ (z i + q) % 3 ^ n - q, ?_, ?_⟩
  · have hw : ((3 : ℝ) ^ k • fun i ↦ (((z i + q) % 3 ^ n - q : ℤ) : ℝ)) ∈ cube (0 : Vec d) (k + n) := by
      refine Root.rootNear_mem_cube_iff.2 fun i ↦ ?_
      have h1 := Int.emod_nonneg (z i + q) h0.ne'
      have h2 := Int.emod_lt_of_pos (z i + q) h0
      have h4 : 2 * |(z i + q) % 3 ^ n - q| < 3 ^ n := by
        rcases abs_cases ((z i + q) % 3 ^ n - q) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      have h5 : (2 * |(((z i + q) % 3 ^ n - q : ℤ) : ℝ)|) < 3 ^ n := by exact_mod_cast h4
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, hp]
      rw [abs_mul, abs_of_pos h3, mul_div_assoc]
      exact mul_lt_mul_of_pos_left (by linarith) h3
    rwa [cube, zero_vadd] at hw
  · funext i
    have h1 : z i = 3 ^ n * ((z i + q) / 3 ^ n) + ((z i + q) % 3 ^ n - q) := by
      have := Int.mul_ediv_add_emod (z i + q) (3 ^ n)
      omega
    have h2 : (z i : ℝ) = 3 ^ n * (((z i + q) / 3 ^ n : ℤ) : ℝ) +
        (((z i + q) % 3 ^ n - q : ℤ) : ℝ) := by exact_mod_cast h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp]
    rw [h2]
    ring

private theorem not_disjoint_of_subset {A B C : Set (Vec d)} {x : Vec d} (hx : x ∈ A) (hB : A ⊆ B)
    (hC : A ⊆ C) : ¬Disjoint B C := fun h ↦ Set.disjoint_left.1 h (hB hx) (hC hx)

/-- **Nested or disjoint cubes.** Let `S` be a set which contains every triadic cube of scale `l` which
meets it. Then the triadic subcubes of `□_r` which do not meet `S` lie in a triadic cube of scale `l` of
`□_r` which does not meet `S`, or are tiled by such cubes. -/
theorem mem_tiledFamily_of_disjoint {l r k : ℤ} (hl : l ≤ r) (hk : k ≤ r) {S : Set (Vec d)}
    (hS : ∀ t : Fin d → ℤ, ¬Disjoint (cube ((3 : ℝ) ^ l • fun i ↦ (t i : ℝ)) l) S →
      cube ((3 : ℝ) ^ l • fun i ↦ (t i : ℝ)) l ⊆ S) {Q : Set (Vec d)}
    (hQ : Q ∈ triadicSubcubes (1 : Mat d) 0 r k) (hd : Disjoint Q S) :
    Q ∈ tiledFamily (1 : Mat d) 0 r l
      {z | z ∈ cellIndex d l r ∧ Disjoint (cube ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l) S} k := by
  obtain ⟨z, hz, rfl⟩ := hQ
  have hsub := perturb_subcube_subset (1 : Mat d) 0 hk hz
  simp only [compare_rotCube_one, zero_add] at hsub hd ⊢
  have hzQ := centre_mem ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k
  rcases le_or_gt k l with hkl | hkl
  · refine .inl ⟨hkl, ?_⟩
    obtain ⟨t, w, hw, he⟩ := exists_coarser_cell hkl z
    have hQt : cube ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k ⊆ cube ((3 : ℝ) ^ l • fun i ↦ (t i : ℝ)) l := by
      have h := perturb_subcube_subset (1 : Mat d) ((3 : ℝ) ^ l • fun i ↦ (t i : ℝ)) hkl hw
      rwa [← he, compare_rotCube_one, compare_rotCube_one] at h
    refine ⟨t, ⟨mem_cellIndex_of_not_disjoint hl (not_disjoint_of_subset hzQ hQt hsub), ?_⟩, ?_⟩
    · by_contra h
      exact not_disjoint_of_subset hzQ subset_rfl (hQt.trans (hS t h)) hd
    · rw [zero_add]
      exact ⟨w, hw, by rw [← he, compare_rotCube_one]⟩
  · refine .inr ⟨hkl, hk, z, hz, by rw [compare_rotCube_one, zero_add], fun y hy ↦ ?_⟩
    obtain ⟨n, hn⟩ := Int.le.dest hkl.le
    have he : ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) + ((3 : ℝ) ^ l • fun i ↦ (y i : ℝ)) =
        (3 : ℝ) ^ l • fun i ↦ ((3 ^ n * z i + y i : ℤ) : ℝ) := by
      funext i
      simp only [← hn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zpow_add₀ (three_ne_zero' ℝ),
        zpow_natCast]
      push_cast
      ring
    have hsub' : cube ((3 : ℝ) ^ l • fun i ↦ ((3 ^ n * z i + y i : ℤ) : ℝ)) l ⊆
        cube ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k := by
      have h := perturb_subcube_subset (1 : Mat d) ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) hkl.le hy
      rwa [he, compare_rotCube_one, compare_rotCube_one] at h
    exact ⟨fun i ↦ 3 ^ n * z i + y i, ⟨mem_cellIndex_of_not_disjoint hl
      (not_disjoint_of_subset (centre_mem _ _) subset_rfl (hsub'.trans hsub)), hd.mono_left hsub'⟩,
      by rw [zero_add, zero_add, he]⟩

/-- A centred cube contains the triadic cubes of a smaller scale which meet it. -/
theorem cube_subset_of_not_disjoint {l p : ℤ} (hl : l ≤ p) (t : Fin d → ℤ)
    (h : ¬Disjoint (cube ((3 : ℝ) ^ l • fun i ↦ (t i : ℝ)) l) (cube 0 p)) :
    cube ((3 : ℝ) ^ l • fun i ↦ (t i : ℝ)) l ⊆ cube 0 p := by
  have h1 := perturb_subcube_subset (1 : Mat d) 0 hl (mem_cellIndex_of_not_disjoint hl h)
  rwa [compare_rotCube_one, compare_rotCube_one, zero_add] at h1

end QuenchedIntermittency.ShellGoodErrors
