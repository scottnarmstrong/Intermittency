module

public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.cellIndex
public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Misc2.SeparatedPairs
import AZCondensed.Prelim.Grid.Partition

/-! # Separated child cubes in the maximal-function argument -/

public section

open Homogenization Algsuperdiff.Section4.Support
open scoped Pointwise

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem unique_child_centre {n l m : ℤ} (hnl : n ≤ l) (hlm : l ≤ m)
    {u : Fin d → ℤ} (hu : u ∈ cellIndex d n m) :
    ∃! v : Fin d → ℤ, v ∈ cellIndex d l m ∧
      triadicLatticePoint n u ∈ cube (triadicLatticePoint l v) l := by
  have hone (w : Vec d) : matVecMul (1 : Mat d) w = w := by
    change Matrix.mulVec (1 : Mat d) w = w
    exact Matrix.one_mulVec w
  have hrot (w : Vec d) (j : ℤ) : rotCube (1 : Mat d) w j = cube w j := by
    rw [rotCube]
    simp only [hone, Set.image_id']
  obtain ⟨hcover, hdisj, _⟩ := AZCondensed.Prelim.cube_grid_partition hnl hlm
    (0 : Vec d) (1 : Matrix.orthogonalGroup (Fin d) ℝ)
  have hcoe : (↑(1 : Matrix.orthogonalGroup (Fin d) ℝ) : Mat d) = 1 := rfl
  simp only [hcoe, zero_add, hone, hrot] at hcover hdisj
  have hgrid : triadicLatticePoint n u ∈ Set.range (triadicLatticePoint n) := ⟨u, rfl⟩
  have hparent : triadicLatticePoint n u ∈ cube (0 : Vec d) m := by
    rw [cube, zero_vadd]
    exact hu
  have hmem : triadicLatticePoint n u ∈ ⋃ v ∈ cellIndex d l m,
      Set.range (triadicLatticePoint n) ∩ cube (triadicLatticePoint l v) l :=
    hcover ▸ ⟨hgrid, hparent⟩
  obtain ⟨v, hv, _, hchild⟩ := Set.mem_iUnion₂.1 hmem
  refine ⟨v, ⟨hv, hchild⟩, ?_⟩
  rintro w ⟨hw, hwchild⟩
  by_contra hne
  exact Set.disjoint_left.1 (hdisj hw hv hne) ⟨hgrid, hwchild⟩ ⟨hgrid, hchild⟩

private theorem dist_lt_of_mem_child_cube {x z : Vec d} {l : ℤ}
    (hx : x ∈ cube z l) : dist x z < (3 : ℝ) ^ l / 2 := by
  rw [dist_eq_norm, pi_norm_lt_iff (by positivity)]
  intro i
  simpa only [Pi.sub_apply, Real.norm_eq_abs, one_div_mul_eq_div] using
    AZCondensed.Prelim.mem_cube_iff_coord.1 hx i

/-- Proposition 6.3 (separated geometry). At the separated distance scale, the two fine grid points
belong to unique child cubes. Their centres satisfy the stated lower and upper distance bounds, and
the larger cubes about those centres have the required Euclidean separation. -/
theorem exists_separated_child_cubes {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (n g₀ : ℤ) (hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + blockLength γ + 1)
    (b : ℕ) (u v : Fin d → ℤ) :
    let h := blockLength γ
    let g (i : ℕ) := g₀ + (i : ℤ) * h
    let x := triadicLatticePoint n u
    let x' := triadicLatticePoint n v
    u ∈ cellIndex d n (g b - 2) → v ∈ cellIndex d n (g b - 2) →
    (2 + Real.sqrt d) * (3 : ℝ) ^ g₀ < ‖x - x'‖ →
    ∃ a : ℕ, a < b ∧ (2 + Real.sqrt d) * (3 : ℝ) ^ g a < ‖x - x'‖ ∧
      ‖x - x'‖ ≤ (2 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1) ∧
      ∃! w : (Fin d → ℤ) × (Fin d → ℤ),
        let z := triadicLatticePoint (g a - 2) w.1
        let z' := triadicLatticePoint (g a - 2) w.2
        w.1 ∈ cellIndex d (g a - 2) (g b - 2) ∧
        w.2 ∈ cellIndex d (g a - 2) (g b - 2) ∧
        x ∈ cube z (g a - 2) ∧ x' ∈ cube z' (g a - 2) ∧
        (1 + Real.sqrt d) * (3 : ℝ) ^ g a ≤ ‖z - z'‖ ∧
        ‖z - z'‖ ≤ (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1) ∧
        ∀ y ∈ cube z (g a), ∀ y' ∈ cube z' (g a),
          Real.sqrt d * (3 : ℝ) ^ g a ≤ Book.Ch02.vecNorm (y - y') := by
  intro h g x x' hu hv hsep
  obtain ⟨a, ⟨hab, hlo, hhi⟩, _⟩ :=
    existsUnique_separated_pair_scale hγ hγ₁ n g₀ hg₀ hg₁ b u v hu hv hsep
  refine ⟨a, hab, hlo, hhi, ?_⟩
  have hh : 0 ≤ h := Int.ceil_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
  have hmono : Monotone g := by
    intro i j hij
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (show (i : ℤ) ≤ (j : ℤ) by exact_mod_cast hij) hh) g₀
  have hna : n ≤ g a - 2 := by
    have ha := mul_nonneg (show 0 ≤ (a : ℤ) by positivity) hh
    dsimp only [g]
    omega
  have hab' : g a - 2 ≤ g b - 2 := sub_le_sub_right (hmono hab.le) 2
  obtain ⟨s, ⟨hs, hxs⟩, hsuniq⟩ := unique_child_centre hna hab' hu
  obtain ⟨t, ⟨ht, hxt⟩, htuniq⟩ := unique_child_centre hna hab' hv
  let z := triadicLatticePoint (g a - 2) s
  let z' := triadicLatticePoint (g a - 2) t
  have hxz : dist x z < (3 : ℝ) ^ (g a - 2) / 2 := dist_lt_of_mem_child_cube hxs
  have hxz_second : dist x' z' < (3 : ℝ) ^ (g a - 2) / 2 := dist_lt_of_mem_child_cube hxt
  have hp : (3 : ℝ) ^ (g a - 2) ≤ (3 : ℝ) ^ g a :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hp' : (3 : ℝ) ^ (g a - 2) ≤ (3 : ℝ) ^ g (a + 1) :=
    hp.trans (zpow_le_zpow_right₀ (by norm_num) (hmono (by omega)))
  have hlow : (1 + Real.sqrt d) * (3 : ℝ) ^ g a ≤ ‖z - z'‖ := by
    have htri := dist_triangle4_left z z' x x'
    rw [dist_comm z x, dist_comm z' x', dist_eq_norm x x', dist_eq_norm z z'] at htri
    linarith only [hlo, htri, hxz, hxz_second, hp]
  have hupp : ‖z - z'‖ ≤ (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1) := by
    have htri := dist_triangle4_left x x' z z'
    rw [dist_eq_norm x x', dist_eq_norm z z'] at htri
    linarith only [hhi, htri, hxz, hxz_second, hp']
  refine ⟨(s, t), ⟨hs, ht, hxs, hxt, hlow, hupp, ?_⟩, ?_⟩
  · intro y hy y' hy'
    have hyz := dist_lt_of_mem_child_cube hy
    have hyz_second := dist_lt_of_mem_child_cube hy'
    have htri := dist_triangle4_left y y' z z'
    rw [dist_eq_norm y y', dist_eq_norm z z'] at htri
    have hsup : Real.sqrt d * (3 : ℝ) ^ g a ≤ ‖y - y'‖ := by
      linarith only [hlow, htri, hyz, hyz_second]
    refine hsup.trans ((pi_norm_le_iff_of_nonneg (Book.Ch02.vecNorm_nonneg _)).2 fun i => ?_)
    exact PiLp.norm_apply_le (WithLp.toLp 2 (y - y')) i
  · intro w hw
    exact Prod.ext (hsuniq w.1 ⟨hw.1, hw.2.2.1⟩) (htuniq w.2 ⟨hw.2.1, hw.2.2.2.1⟩)

end AZCondensed.Maximal
