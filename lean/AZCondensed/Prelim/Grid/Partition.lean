module

public import AZCondensed.Prelim.Grid.Cover
public import AZCondensed.Frozen.Defs.rotCube
public import Mathlib.Data.Set.Card
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Homogenization.Geometry.TriadicCubeTranslation
import Homogenization.Geometry.TriadicPartition

/-! # Exact partition of the fine lattice by coarser open cubes

Adapted from `AnomalousScaling/Prelim/HomogDet/Besov.lean` (open cube identification) and
`AnomalousScaling/Model/CellPartition/Basic.lean` (descendant disjointness). Fineness and oddness
exclude points of the lattice on the faces; the ABK descendant enumeration gives the count. -/

public section

open Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open scoped Pointwise

namespace AZCondensed.Prelim

variable {d : ℕ}

private theorem grid_zpow_factor {k l : ℤ} (hkl : k ≤ l) :
    (3 : ℝ) ^ l = (3 : ℝ) ^ k * (3 : ℝ) ^ (l - k).toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  congr 1
  omega

private theorem grid_latticePoint_injective (k : ℤ) :
    Function.Injective (triadicLatticePoint (d := d) k) := by
  intro a b hab
  funext j
  have hj := congrFun hab j
  change (3 : ℝ) ^ k * (a j : ℝ) = (3 : ℝ) ^ k * (b j : ℝ) at hj
  exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℝ) ^ k ≠ 0) hj

private theorem grid_latticePoint_add {k l : ℤ} (hkl : k ≤ l) (a b : Fin d → ℤ) :
    triadicLatticePoint k (fun j => (3 : ℤ) ^ (l - k).toNat * a j + b j) =
      triadicLatticePoint l a + triadicLatticePoint k b := by
  funext j
  change (3 : ℝ) ^ k * (((3 : ℤ) ^ (l - k).toNat * a j + b j : ℤ) : ℝ) =
    (3 : ℝ) ^ l * (a j : ℝ) + (3 : ℝ) ^ k * (b j : ℝ)
  rw [grid_zpow_factor hkl]
  push_cast
  ring

/-- Translating the fine lattice by a coarser lattice point preserves it. -/
theorem range_latticePoint_add_eq {k l : ℤ} (hkl : k ≤ l) (a : Fin d → ℤ) :
    Set.range (fun b => triadicLatticePoint l a + triadicLatticePoint k b) =
      Set.range (triadicLatticePoint k) := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨_, grid_latticePoint_add hkl a b⟩
  · rintro ⟨b, rfl⟩
    let c : Fin d → ℤ := fun j => b j - (3 : ℤ) ^ (l - k).toNat * a j
    refine ⟨c, ?_⟩
    have h := grid_latticePoint_add hkl a c
    have he : (fun j => (3 : ℤ) ^ (l - k).toNat * a j + c j) = b := by
      funext j
      dsimp only [c]
      omega
    rw [he] at h
    exact h.symm

/-- Grid points do not lie on faces of a coarser cube. -/
private theorem grid_mem_open_of_mem_halfOpen {k l : ℤ} (hkl : k ≤ l)
    {b : Fin d → ℤ} (hb : triadicLatticePoint k b ∈ cubeSet (originCube d l)) :
    triadicLatticePoint k b ∈ openCubeSet (originCube d l) := by
  rw [mem_cubeSet_originCube_iff] at hb
  rw [mem_openCubeSet_originCube_iff]
  intro j
  refine ⟨lt_of_le_of_ne (hb j).1 ?_, (hb j).2⟩
  intro he
  change -(1 / 2 : ℝ) * (3 : ℝ) ^ l = (3 : ℝ) ^ k * (b j : ℝ) at he
  rw [grid_zpow_factor hkl] at he
  have hr : -(3 : ℝ) ^ (l - k).toNat = 2 * (b j : ℝ) := by
    apply mul_left_cancel₀ (by positivity : (3 : ℝ) ^ k ≠ 0)
    linarith only [he]
  have hz : -(3 : ℤ) ^ (l - k).toNat = 2 * b j := by exact_mod_cast hr
  obtain ⟨q, hq⟩ := (show Odd (3 : ℤ) by exact ⟨1, by norm_num⟩).pow (n := (l - k).toNat)
  omega

private theorem grid_cube_lattice_eq (l : ℤ) (a : Fin d → ℤ) :
    cube (triadicLatticePoint l a) l = openCubeSet (⟨l, a⟩ : TriadicCube d) := by
  rw [openCubeSet_eq_translateSet_originCube_of_triadicCube, cube]
  ext x
  rw [mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub]
  have h : triadicCubeShift (⟨l, a⟩ : TriadicCube d) = triadicLatticePoint l a := by
    funext j
    exact mul_comm _ _
  rw [h]

/-- Number of scale-`k` lattice indices in the scale-`l` origin cube. -/
theorem ncard_cellIndex {k l : ℤ} (hkl : k ≤ l) :
    (cellIndex d k l).ncard = 3 ^ (d * (l - k).toNat) := by
  have h : cellIndex d k l = (latticeCubeFinset d k l : Set (Fin d → ℤ)) := by
    ext b
    exact (mem_latticeCubeFinset_iff hkl b).symm
  rw [h, Set.ncard_coe_finset, latticeCubeFinset_card hkl, ← pow_mul]

private theorem grid_origin_partition {k l m : ℤ} (hkl : k ≤ l) (hlm : l ≤ m) :
    let G := Set.range (triadicLatticePoint (d := d) k)
    let P := fun a => G ∩ cube (triadicLatticePoint l a) l
    G ∩ cube 0 m = ⋃ a ∈ cellIndex d l m, P a ∧
      (cellIndex d l m).PairwiseDisjoint P ∧
      ∀ a ∈ cellIndex d l m, (P a).ncard = 3 ^ (d * (l - k).toNat) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨b, rfl⟩, hx⟩
      rw [cube, zero_vadd] at hx
      obtain ⟨a, ha, hc⟩ := exists_mem_latticeCubeSet_sub_mem_cubeSet hlm hx
      have hb : triadicLatticePoint k b ∈
          Set.range (fun c => triadicLatticePoint l a + triadicLatticePoint k c) := by
        rw [range_latticePoint_add_eq hkl]
        exact ⟨b, rfl⟩
      obtain ⟨c, he⟩ := hb
      have hd : triadicLatticePoint k c ∈ cubeSet (originCube d l) := by
        rw [← he, add_sub_cancel_left] at hc
        exact hc
      have hopen := grid_mem_open_of_mem_halfOpen hkl hd
      refine Set.mem_iUnion₂.2 ⟨a, ha, ⟨⟨b, rfl⟩, ?_⟩⟩
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, ← he, vadd_eq_add, neg_add_cancel_left]
      exact hopen
    · intro hx
      obtain ⟨a, ha, hxg, hxc⟩ := Set.mem_iUnion₂.1 hx
      refine ⟨hxg, (cube_subset_cube_iff hlm _ _).2 ?_ hxc⟩
      simpa only [sub_zero] using latticePoint_margin hlm ha
  · intro a ha b hb hab
    have hdesc (v : Fin d → ℤ) (hv : v ∈ cellIndex d l m) :
        (⟨l, v⟩ : TriadicCube d) ∈ descendantsAtScale (originCube d m) l :=
      (mem_descendantsAtScale_originCube_iff hlm _).2 ⟨rfl, hv⟩
    have hdisj := pairwiseDisjoint_descendantsAtScale (originCube d m) hlm
      (hdesc a ha) (hdesc b hb) (fun h => hab (congrArg TriadicCube.index h))
    simp only [Function.onFun] at hdisj ⊢
    rw [grid_cube_lattice_eq, grid_cube_lattice_eq]
    exact hdisj.mono (Set.inter_subset_right.trans (openCubeSet_subset_cubeSet _))
      (Set.inter_subset_right.trans (openCubeSet_subset_cubeSet _))
  · intro a _
    have he : Set.range (triadicLatticePoint (d := d) k) ∩ cube (triadicLatticePoint l a) l =
        (fun b => triadicLatticePoint l a + triadicLatticePoint k b) '' cellIndex d k l := by
      rw [← range_latticePoint_add_eq hkl a]
      ext x
      constructor
      · rintro ⟨⟨b, rfl⟩, hb⟩
        rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left] at hb
        exact ⟨b, hb, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        refine ⟨⟨b, rfl⟩, ?_⟩
        rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left]
        exact hb
    have hinj : Function.Injective (fun b => triadicLatticePoint l a + triadicLatticePoint k b) :=
      (add_right_injective _).comp (grid_latticePoint_injective k)
    rw [he, Set.ncard_image_of_injective _ hinj, ncard_cellIndex hkl]

/-- Equation (2.2). The shifted fine grid in the parent is the disjoint union of the fine grids in
each coarse subcube, also after rotation. For a centre on the coarse lattice the shifted and
unshifted grids coincide. -/
theorem cube_grid_partition {k l m : ℤ} (hkl : k ≤ l) (hlm : l ≤ m) (y : Vec d)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    let G := Set.range (fun b => matVecMul R.1 (y + triadicLatticePoint k b))
    let P := fun a => G ∩ rotCube R.1 (y + triadicLatticePoint l a) l
    G ∩ rotCube R.1 y m = ⋃ a ∈ cellIndex d l m, P a ∧
      (cellIndex d l m).PairwiseDisjoint P ∧
      ∀ a ∈ cellIndex d l m, (P a).ncard = 3 ^ (d * (l - k).toNat) := by
  let F : Vec d → Vec d := fun t => matVecMul R.1 (y + t)
  have hF : Function.Injective F :=
    (Matrix.UnitaryGroup.toLinearEquiv R).injective.comp (add_right_injective y)
  have hmap (a : Vec d) (j : ℤ) : F '' cube a j = rotCube R.1 (y + a) j := by
    have htrans : (fun t : Vec d => y + t) '' cube a j = cube (y + a) j := by
      change y +ᵥ cube a j = cube (y + a) j
      simp only [cube, vadd_vadd]
    rw [rotCube, ← htrans, Set.image_image]
  have hg : F '' Set.range (triadicLatticePoint (d := d) k) =
      Set.range (fun b => matVecMul R.1 (y + triadicLatticePoint k b)) :=
    (Set.range_comp' F _).symm
  have hp (a : Fin d → ℤ) :
      F '' (Set.range (triadicLatticePoint k) ∩ cube (triadicLatticePoint l a) l) =
        Set.range (fun b => matVecMul R.1 (y + triadicLatticePoint k b)) ∩
          rotCube R.1 (y + triadicLatticePoint l a) l := by
    rw [Set.image_inter hF, hg, hmap]
  obtain ⟨heq, hdisj, hcard⟩ := grid_origin_partition (d := d) hkl hlm
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun S : Set (Vec d) => F '' S) heq
    rw [Set.image_inter hF, hg, hmap, add_zero, Set.image_iUnion₂] at h
    simpa only [hp] using h
  · intro a ha b hb hab
    simp only [Function.onFun]
    rw [← hp, ← hp, Set.disjoint_image_iff hF]
    exact hdisj ha hb hab
  · intro a ha
    rw [← hp, Set.ncard_image_of_injective _ hF]
    exact hcard a ha

end AZCondensed.Prelim
