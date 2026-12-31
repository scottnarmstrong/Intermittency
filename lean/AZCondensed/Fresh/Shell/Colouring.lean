module

public import AZCondensed.Frozen.Defs.cube
import Mathlib.Data.Int.ModEq

/-! # Residue classes of unit cubes
Adapted from `AnomalousScaling/Prelim/Shell/Independence.lean`. The modulus here is the smaller one
used in the paper. -/

public section

open Homogenization
open scoped Pointwise

namespace AZCondensed.Fresh.Shell

/-- Coordinate separation of points in two cubes of the same size. -/
theorem cube_coord_gap {d : ℕ} {a b u v : Vec d} {m : ℤ}
    (hu : u ∈ cube a m) (hv : v ∈ cube b m) (i : Fin d) :
    |a i - b i| - (3 : ℝ) ^ m < |u i - v i| := by
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hu hv
  have ha := hu i
  have hb := hv i
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply] at ha hb
  have h₁ : |a i - u i| < (3 : ℝ) ^ m / 2 := by
    exact abs_lt.2 ⟨by linarith only [ha.2], by linarith only [ha.1]⟩
  have h₂ : |v i - b i| < (3 : ℝ) ^ m / 2 := by
    exact abs_lt.2 ⟨by linarith only [hb.1], by linarith only [hb.2]⟩
  have ht := (abs_add_le (a i - u i + (u i - v i)) (v i - b i)).trans
    (add_le_add_left (abs_add_le (a i - u i) (u i - v i)) _)
  rw [show a i - u i + (u i - v i) + (v i - b i) = a i - b i by ring] at ht
  linarith only [ht, h₁, h₂]

private theorem lattice_gap {N : ℕ} (hN : 0 < N) {s t : ℤ} (hne : s ≠ t)
    (hmod : s % (N : ℤ) = t % (N : ℤ)) : (N : ℝ) ≤ |(s : ℝ) - t| := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.1 (show t ≡ s [ZMOD N] from hmod.symm)
  have hq0 : q ≠ 0 := by
    intro he
    rw [he, mul_zero, sub_eq_zero] at hq
    exact hne hq
  have hq' : (1 : ℤ) ≤ |q| := by
    have := abs_pos.2 hq0
    omega
  have h : (N : ℤ) ≤ |s - t| := by
    rw [hq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℤ))]
    exact le_mul_of_one_le_right (by positivity) hq'
  exact_mod_cast h

private theorem lattice_cube_injective {d : ℕ} (z : Vec d) :
    Function.Injective (fun b : Fin d → ℤ ↦ cube (z + fun i ↦ (b i : ℝ)) 0) := by
  intro b b' h
  change cube (z + fun i ↦ (b i : ℝ)) 0 = cube (z + fun i ↦ (b' i : ℝ)) 0 at h
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ b' i := Function.ne_iff.mp hne
  have hmem : z + (fun i ↦ (b i : ℝ)) ∈ cube (z + fun i ↦ (b i : ℝ)) 0 := by
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel, mem_openCubeSet_originCube_iff]
    intro i
    norm_num
  have hgap := cube_coord_gap hmem (h ▸ hmem) i
  simp only [Pi.add_apply, sub_self, abs_zero, zpow_zero] at hgap
  rw [show z i + (b i : ℝ) - (z i + (b' i : ℝ)) = (b i : ℝ) - b' i by ring] at hgap
  have hlow := lattice_gap (N := 1) (by decide) hi (by simp)
  norm_num at hlow
  linarith only [hgap, hlow]

/-- Lemma 4.2 (colouring). The unit subcubes of a translated triadic cube partition into residue
classes, and any two distinct cubes in one class are separated by at least √d. -/
theorem unitCube_residue_partition {d : ℕ} (z : Vec d) (m : ℕ) :
    let N := 1 + ⌈Real.sqrt (d : ℝ)⌉₊
    let Q := {U : Set (Vec d) | ∃ b : Fin d → ℤ,
      (fun i ↦ (b i : ℝ)) ∈ cube 0 (m : ℤ) ∧ U = cube (z + fun i ↦ (b i : ℝ)) 0}
    let A := fun a : Fin d → Fin N ↦ {U : Set (Vec d) | ∃ b : Fin d → ℤ,
      (fun i ↦ (b i : ℝ)) ∈ cube 0 (m : ℤ) ∧
      (∀ i, b i % (N : ℤ) = (a i : ℕ)) ∧ U = cube (z + fun i ↦ (b i : ℝ)) 0}
    Q = (⋃ a, A a) ∧
      Set.PairwiseDisjoint Set.univ A ∧
      ∀ a U V, U ∈ A a → V ∈ A a → U ≠ V →
        ∀ u ∈ U, ∀ v ∈ V, Real.sqrt d ≤ Book.Ch02.vecNorm (u - v) := by
  classical
  dsimp only
  let N := 1 + ⌈Real.sqrt (d : ℝ)⌉₊
  have hN : 0 < N := by dsimp [N]; positivity
  change _ = (⋃ a : Fin d → Fin N, _) ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · ext U
    constructor
    · rintro ⟨b, hb, rfl⟩
      let a : Fin d → Fin N := fun i ↦
        ⟨(b i % (N : ℤ)).toNat, by
          have hNz : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
          have := Int.emod_lt_of_pos (b i) hNz
          omega⟩
      exact Set.mem_iUnion.2 ⟨a, b, hb, fun i ↦
        (Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN.ne'))).symm, rfl⟩
    · intro h
      obtain ⟨a, b, hb, _, rfl⟩ := Set.mem_iUnion.1 h
      exact ⟨b, hb, rfl⟩
  · intro a _ a' _ hne
    refine Set.disjoint_left.2 ?_
    rintro U ⟨b, _, hm, rfl⟩ ⟨b', _, hm', he⟩
    have hbb := lattice_cube_injective z he
    subst b'
    apply hne
    funext i
    apply Fin.ext
    exact_mod_cast (hm i).symm.trans (hm' i)
  · rintro a U V ⟨b, _, hb, rfl⟩ ⟨b', _, hb', rfl⟩ hne u hu v hv
    have hbb : b ≠ b' := fun h ↦ hne (h ▸ rfl)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hbb
    have hlow := lattice_gap hN hi ((hb i).trans (hb' i).symm)
    have hgap := cube_coord_gap hu hv i
    simp only [zpow_zero, Pi.add_apply] at hgap
    rw [show z i + (b i : ℝ) - (z i + (b' i : ℝ)) = (b i : ℝ) - b' i by ring] at hgap
    have hs : Real.sqrt (d : ℝ) ≤ (N : ℝ) - 1 := by
      simpa [N] using Nat.le_ceil (Real.sqrt (d : ℝ))
    exact (by linarith only [hs, hlow, hgap] : Real.sqrt d ≤ |u i - v i|).trans
      (PiLp.norm_apply_le (WithLp.toLp 2 (u - v)) i)

end AZCondensed.Fresh.Shell
