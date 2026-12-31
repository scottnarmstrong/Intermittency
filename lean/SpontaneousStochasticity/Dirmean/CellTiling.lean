module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import SpontaneousStochasticity.Ergodic.LatticeCovering

/-! # The cell patch count and overlap -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization
open SpontaneousStochasticity.Ergodic

/-- Only finitely many lattice-centered patches meet the cell's interior
support, with a count comparable to the ratio of the two cube volumes. -/
theorem exists_dirichlet_cell_patch_finset (d : ℕ) {m k : ℤ} (hk : 3 ≤ k) :
    let z := fun l : Fin d → ℤ => (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
    let W := openCube (0 : Vec d) ((2 / 3) * (3 : ℝ) ^ (m + k))
    ∃ T : Finset (Fin d → ℤ),
      (∀ l, l ∈ T ↔ (openCube (z l) ((3 : ℝ) ^ m) ∩ W).Nonempty) ∧
        (T.card : ℝ) ≤ (7 : ℝ) ^ d * (((3 : ℝ) ^ k) ^ d) := by
  classical
  intro z W
  let a := (3 : ℝ) ^ (m - 1)
  let N := (3 : ℕ) ^ k.toNat
  let S := latticeCube (0 : Fin d → ℤ) (3 * N)
  let T := S.filter fun l => (openCube (z l) ((3 : ℝ) ^ m) ∩ W).Nonempty
  have ha : 0 < a := zpow_pos (show (0 : ℝ) < 3 by norm_num) _
  have hN : (N : ℝ) = (3 : ℝ) ^ k := by
    rw [show k = (k.toNat : ℤ) from (Int.toNat_of_nonneg (by omega)).symm]
    simp only [N, Nat.cast_pow, Nat.cast_ofNat, zpow_natCast]
  have hN₃ : (3 : ℝ) ≤ N := by
    rw [hN]
    exact (zpow_one (3 : ℝ)).symm.le.trans
      (zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) (show (1 : ℤ) ≤ k by omega))
  have he₁ : (3 : ℝ) ^ m = a * 3 := by
    calc
      (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 1 + 1) := by rw [sub_add_cancel]
      _ = a * 3 := by rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  have he₂ : (3 : ℝ) ^ (m + k) = a * 3 * (N : ℝ) := by
    rw [hN, ← he₁, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  refine ⟨T, ?_, ?_⟩
  · intro l
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, hx, hx'⟩ := h
    change l ∈ latticeCube (0 : Fin d → ℤ) (3 * N)
    rw [latticeCube, Fintype.mem_piFinset]
    intro i
    have hxi := hx i (Set.mem_univ _)
    have hxi' := hx' i (Set.mem_univ _)
    change a * (l i : ℝ) - (3 : ℝ) ^ m / 2 < x i ∧
      x i < a * (l i : ℝ) + (3 : ℝ) ^ m / 2 at hxi
    change 0 - (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 < x i ∧
      x i < 0 + (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 at hxi'
    rw [he₁] at hxi
    rw [he₂] at hxi'
    have haux : a * 3 ≤ a * (N : ℝ) := mul_le_mul_of_nonneg_left hN₃ ha.le
    have hneg : a * (-(3 * (N : ℝ))) ≤ a * (l i : ℝ) := by
      linarith only [hxi.2, hxi'.1, haux, ha]
    have hpos : a * (l i : ℝ) ≤ a * (3 * (N : ℝ)) := by
      linarith only [hxi.1, hxi'.2, haux, ha]
    have hlo := le_of_mul_le_mul_left hneg ha
    have hhi := le_of_mul_le_mul_left hpos ha
    rw [Finset.mem_Icc]
    exact ⟨by simpa only [Pi.zero_apply, zero_sub, Nat.cast_mul, Nat.cast_ofNat] using!
        (show -((3 * N : ℕ) : ℤ) ≤ l i by exact_mod_cast hlo),
      by simpa only [Pi.zero_apply, zero_add] using!
        (show l i ≤ ((3 * N : ℕ) : ℤ) by exact_mod_cast hhi)⟩
  · have hTS : T.card ≤ S.card := Finset.card_filter_le _ _
    have hsize : (S.card : ℝ) ≤ (7 : ℝ) ^ d * (((3 : ℝ) ^ k) ^ d) := by
      dsimp only [S]
      rw [latticeCube_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one, ← mul_pow, ← hN]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hN₃]) _
    exact (Nat.cast_le.mpr hTS).trans hsize

/-- At each spatial point at most 29 lattice positions per coordinate
can contribute a patch at scale (m+2). -/
theorem dirichlet_patch_overlap_bound {d : ℕ} (T : Finset (Fin d → ℤ)) (m : ℤ) (x : Vec d) :
    open Classical in
    let z := fun l : Fin d → ℤ => (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
    let V := fun l => openCube (z l) ((3 : ℝ) ^ (m + 2))
    (T.filter fun l => x ∈ V l).card ≤ 29 ^ d := by
  classical
  intro z V
  let a := (3 : ℝ) ^ (m - 1)
  have ha : 0 < a := zpow_pos (show (0 : ℝ) < 3 by norm_num) _
  let b := fun i : Fin d => ⌊x i / a⌋
  have he : (3 : ℝ) ^ (m + 2) = a * 27 := by
    dsimp only [a]
    rw [show m + 2 = m - 1 + 3 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hsub : (T.filter fun l => x ∈ V l) ⊆ latticeCube b 14 := by
    intro l hl
    have hx := (Finset.mem_filter.mp hl).2
    rw [latticeCube, Fintype.mem_piFinset]
    intro i
    have hxi := hx i (Set.mem_univ _)
    change a * (l i : ℝ) - (3 : ℝ) ^ (m + 2) / 2 < x i ∧
      x i < a * (l i : ℝ) + (3 : ℝ) ^ (m + 2) / 2 at hxi
    rw [he] at hxi
    have hlo : (b i : ℝ) ≤ x i / a := Int.floor_le _
    have hhi : x i / a < (b i : ℝ) + 1 := Int.lt_floor_add_one _
    have h₁ : (l i : ℝ) - 27 / 2 < x i / a := (lt_div_iff₀ ha).mpr (by
      nlinarith only [hxi.1])
    have h₂ : x i / a < (l i : ℝ) + 27 / 2 := (div_lt_iff₀ ha).mpr (by
      nlinarith only [hxi.2])
    rw [Finset.mem_Icc]
    constructor
    · by_contra! h
      have hh : (l i : ℝ) ≤ (b i : ℝ) - 15 := by exact_mod_cast (show l i ≤ b i - 15 by omega)
      linarith only [hlo, h₂, hh]
    · by_contra! h
      have hh : (b i : ℝ) + 15 ≤ (l i : ℝ) := by exact_mod_cast (show b i + 15 ≤ l i by omega)
      linarith only [hhi, h₁, hh]
  exact (Finset.card_le_card hsub).trans_eq (by rw [latticeCube_card])

end SpontaneousStochasticity.Dirmean
