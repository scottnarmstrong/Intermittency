module

public import AZCondensed.Frozen.Defs.latticeAverage
public import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import AZCondensed.Prelim.Grid.Partition

/-! # Arithmetic averages over nested lattices -/

public section

open Homogenization Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open scoped Pointwise BigOperators

namespace AZCondensed.TwoLevel

variable {d : ℕ}

theorem latticeAverage_eq_sum {k l : ℤ} (hkl : k ≤ l) (x : Vec d) (f : Vec d → ℝ) :
    latticeAverage x k l f =
      (∑ a ∈ latticeCubeFinset d k l, f (x + triadicLatticePoint k a)) /
        (3 ^ (d * (l - k).toNat) : ℕ) := by
  have h : cellIndex d k l = (latticeCubeFinset d k l : Set (Fin d → ℤ)) := by
    ext b
    exact (mem_latticeCubeFinset_iff hkl b).symm
  rw [latticeAverage, Prelim.ncard_cellIndex hkl, h, finsum_mem_coe_finset]
  rfl

private theorem gridPoint_injective (x : Vec d) (k : ℤ) :
    Function.Injective (fun a : Fin d → ℤ ↦ x + triadicLatticePoint k a) := by
  intro a b hab
  have h := add_left_cancel hab
  funext i
  have hi := congrFun h i
  change (3 : ℝ) ^ k * (a i : ℝ) = (3 : ℝ) ^ k * (b i : ℝ) at hi
  exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℝ) ^ k ≠ 0) hi

private theorem image_grid_eq {k l : ℤ} (x : Vec d) :
    (fun b ↦ x + triadicLatticePoint k b) '' (cellIndex d k l) =
      Set.range (fun b ↦ x + triadicLatticePoint k b) ∩ cube x l := by
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨⟨b, rfl⟩, ?_⟩
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left]
    exact hb
  · rintro ⟨⟨b, rfl⟩, hb⟩
    refine ⟨b, ?_, rfl⟩
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left] at hb
    exact hb

/-- The arithmetic mean over a fine grid is the nested mean over its coarse cells. -/
theorem latticeAverage_nested {k l m : ℤ} (hkl : k ≤ l) (hlm : l ≤ m) (x : Vec d)
    (f : Vec d → ℝ) :
    latticeAverage x l m (fun z ↦ latticeAverage z k l f) = latticeAverage x k m f := by
  classical
  let A := latticeCubeFinset d l m
  let B := latticeCubeFinset d k l
  let C := latticeCubeFinset d k m
  let F (a : Fin d → ℤ) := x + triadicLatticePoint l a
  let P (a : Fin d → ℤ) := B.image (fun b ↦ F a + triadicLatticePoint k b)
  let Q := C.image (fun b ↦ x + triadicLatticePoint k b)
  have hA : (A : Set (Fin d → ℤ)) = cellIndex d l m := by
    ext a; exact mem_latticeCubeFinset_iff hlm a
  have hB : (B : Set (Fin d → ℤ)) = cellIndex d k l := by
    ext b; exact mem_latticeCubeFinset_iff hkl b
  have hC : (C : Set (Fin d → ℤ)) = cellIndex d k m := by
    ext b; exact mem_latticeCubeFinset_iff (hkl.trans hlm) b
  have hQ : (Q : Set (Vec d)) = Set.range (fun b ↦ x + triadicLatticePoint k b) ∩ cube x m := by
    change (↑(C.image (fun b ↦ x + triadicLatticePoint k b)) : Set (Vec d)) = _
    rw [Finset.coe_image, hC, image_grid_eq]
  have hP (a : Fin d → ℤ) : (P a : Set (Vec d)) =
      Set.range (fun b ↦ x + triadicLatticePoint k b) ∩ cube (F a) l := by
    change (↑(B.image (fun b ↦ F a + triadicLatticePoint k b)) : Set (Vec d)) = _
    rw [Finset.coe_image, hB, image_grid_eq]
    congr 1
    have h := congrArg (Set.image (x + ·)) (Prelim.range_latticePoint_add_eq hkl a)
    simpa only [← Set.range_comp', F, add_assoc] using h
  obtain ⟨hunion, hdisj, _⟩ := Prelim.cube_grid_partition hkl hlm x (1 : Matrix.orthogonalGroup (Fin d) ℝ)
  have hone : (↑(1 : Matrix.orthogonalGroup (Fin d) ℝ) : Mat d) = 1 := rfl
  have hid : matVecMul (1 : Mat d) = id := funext Matrix.one_mulVec
  simp only [hone, rotCube, hid, id_eq, Set.image_id'] at hunion hdisj
  have hu : (Q : Set (Vec d)) = ⋃ a ∈ cellIndex d l m, (P a : Set (Vec d)) := by
    rw [hQ]
    simpa only [hP, F] using hunion
  have hd : Set.PairwiseDisjoint (A : Set (Fin d → ℤ)) P := by
    intro a ha b hb hab
    rw [hA] at ha hb
    have hd' := hdisj ha hb hab
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    have hd'' : Disjoint (P a : Set (Vec d)) (P b : Set (Vec d)) := by
      simpa only [hP, F, Function.onFun] using hd'
    exact Set.disjoint_left.mp hd'' hva hvb
  have he : Q = A.biUnion P := by
    apply Finset.coe_injective
    rw [hu, Finset.coe_biUnion, hA]
  have hs : (∑ b ∈ C, f (x + triadicLatticePoint k b)) =
      ∑ a ∈ A, ∑ b ∈ B, f (F a + triadicLatticePoint k b) := by
    calc
      _ = ∑ v ∈ Q, f v := (Finset.sum_image (f := f) (gridPoint_injective x k).injOn).symm
      _ = ∑ a ∈ A, ∑ v ∈ P a, f v := by rw [he, Finset.sum_biUnion hd]
      _ = _ := Finset.sum_congr rfl fun a _ ↦
        Finset.sum_image (f := f) (gridPoint_injective (F a) k).injOn
  have hcount : (3 : ℝ) ^ (d * (m - k).toNat) =
      (3 : ℝ) ^ (d * (m - l).toNat) * (3 : ℝ) ^ (d * (l - k).toNat) := by
    rw [← pow_add, ← Nat.mul_add]
    congr 2
    omega
  rw [latticeAverage_eq_sum hlm, latticeAverage_eq_sum (hkl.trans hlm)]
  simp_rw [latticeAverage_eq_sum hkl, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.sum_div, hcount, div_div]
  change (∑ a ∈ A, ∑ b ∈ B, f (F a + triadicLatticePoint k b)) / _ = _
  rw [hs, mul_comm ((3 : ℝ) ^ (d * (l - k).toNat))]

end AZCondensed.TwoLevel
