module

public import AZCondensed.Frozen.Defs.latticeAverage
public import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import AZCondensed.Prelim.Grid.Partition
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integration of the finite lattice averages in the growth step -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Provider.Annular Algsuperdiff.Section4.Support
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.Induction

variable {d : ℕ}

private theorem finite_grid_eq {k l : ℤ} (hkl : k ≤ l) :
    cellIndex d k l = (latticeCubeFinset d k l : Set (Fin d → ℤ)) := by
  ext i
  exact (mem_latticeCubeFinset_iff hkl i).symm

/-- An arithmetic lattice average is the integral against the uniform measure
on its index set. The finite sum commutes with integration. -/
theorem integral_latticeAverage_growth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k l : ℤ} (hkl : k ≤ l) (x : Vec d) (f : Vec d → Ω → ℝ)
    (hf : ∀ i ∈ cellIndex d k l, Integrable (f (x + triadicLatticePoint k i)) μ) :
    Integrable (fun ω ↦ latticeAverage x k l (fun y ↦ f y ω)) μ ∧
    (∫ ω, latticeAverage x k l (fun y ↦ f y ω) ∂μ) =
      latticeAverage x k l (fun y ↦ ∫ ω, f y ω ∂μ) := by
  classical
  rw [finite_grid_eq hkl] at hf
  simp only [latticeAverage, finite_grid_eq hkl, finsum_mem_coe_finset]
  constructor
  · simp only [div_eq_mul_inv]
    exact (integrable_finsetSum (latticeCubeFinset d k l) hf).mul_const _
  · rw [integral_div]
    congr 1
    exact integral_finsetSum _ hf

/-- Comparison of lattice averages by a pointwise inequality on the grid. -/
private theorem latticeAverage_growth_mono {k l : ℤ} (hkl : k ≤ l) (x : Vec d) {f g : Vec d → ℝ}
    (hfg : ∀ i ∈ cellIndex d k l, f (x + triadicLatticePoint k i) ≤ g (x + triadicLatticePoint k i)) :
    latticeAverage x k l f ≤ latticeAverage x k l g := by
  classical
  rw [finite_grid_eq hkl] at hfg
  simp only [latticeAverage, finite_grid_eq hkl, finsum_mem_coe_finset]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hfg) (Nat.cast_nonneg _)

/-- Arithmetic lattice averaging preserves affine bounds, including the two
signs of an absolute error. -/
theorem abs_latticeAverage_sub_le_mul_growth {k l : ℤ} (hkl : k ≤ l)
    (x : Vec d) (f g : Vec d → ℝ) (A B : ℝ)
    (hg : ∀ i ∈ cellIndex d k l, |f (x + triadicLatticePoint k i) -
      A * g (x + triadicLatticePoint k i)| ≤ B * g (x + triadicLatticePoint k i)) :
    |latticeAverage x k l f - A * latticeAverage x k l g| ≤ B * latticeAverage x k l g := by
  classical
  have hm (C : ℝ) : latticeAverage x k l (fun y ↦ C * g y) = C * latticeAverage x k l g := by
    simp only [latticeAverage, finite_grid_eq hkl, finsum_mem_coe_finset, ← Finset.mul_sum, mul_div_assoc]
  have hlo := latticeAverage_growth_mono hkl x (f := fun y ↦ (A - B) * g y) (g := f)
    (fun i hi ↦ by linarith only [(abs_le.mp (hg i hi)).1])
  have hup := latticeAverage_growth_mono hkl x (f := f) (g := fun y ↦ (A + B) * g y)
    (fun i hi ↦ by linarith only [(abs_le.mp (hg i hi)).2])
  rw [hm] at hlo hup
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩

/-- The arithmetic average of a constant on a lattice grid equals the constant. -/
theorem latticeAverage_growth_const {k l : ℤ} (hkl : k ≤ l) (x : Vec d) (a : ℝ) :
    latticeAverage x k l (fun _ ↦ a) = a := by
  classical
  rw [latticeAverage, finite_grid_eq hkl, finsum_mem_coe_finset, Finset.sum_const,
    Set.ncard_coe_finset, nsmul_eq_mul]
  have hcard := latticeCubeFinset_card (d := d) hkl
  rw [hcard]
  exact mul_div_cancel_left₀ a (by positivity)

private theorem growth_grid_partition {k l m : ℤ} (hkl : k ≤ l) (hlm : l ≤ m) (x : Vec d) :
    let G := Set.range (fun b ↦ x + triadicLatticePoint k b)
    let P := fun a ↦ G ∩ cube (x + triadicLatticePoint l a) l
    G ∩ cube x m = ⋃ a ∈ cellIndex d l m, P a ∧ (cellIndex d l m).PairwiseDisjoint P := by
  obtain ⟨hu, hd, _⟩ := Prelim.cube_grid_partition hkl hlm x (1 : Matrix.orthogonalGroup (Fin d) ℝ)
  have he : (↑(1 : Matrix.orthogonalGroup (Fin d) ℝ) : Mat d) = 1 := rfl
  have hid : matVecMul (1 : Mat d) = id := funext Matrix.one_mulVec
  exact ⟨by simpa only [he, hid, id_eq, rotCube, Set.image_id'] using hu,
    by simpa only [he, hid, id_eq, rotCube, Set.image_id'] using hd⟩

private theorem grid_image_growth {k l : ℤ} (x : Vec d) :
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

private theorem grid_injective_growth (x : Vec d) (k : ℤ) :
    Function.Injective (fun a : Fin d → ℤ ↦ x + triadicLatticePoint k a) := by
  intro a b hab
  funext i
  have hi := congrFun (add_left_cancel hab) i
  change (3 : ℝ) ^ k * (a i : ℝ) = (3 : ℝ) ^ k * (b i : ℝ) at hi
  exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℝ) ^ k ≠ 0) hi

/-- A fine lattice point in a child cube is on the parent grid. -/
theorem growth_mem_parent_grid {k l m : ℤ} (hkl : k ≤ l) (hlm : l ≤ m) (x : Vec d)
    {a b : Fin d → ℤ} (ha : a ∈ cellIndex d l m) (hb : b ∈ cellIndex d k l) :
    x + triadicLatticePoint l a + triadicLatticePoint k b ∈
      (fun i ↦ x + triadicLatticePoint k i) '' (cellIndex d k m) := by
  rw [grid_image_growth]
  have hpart := (growth_grid_partition hkl hlm x).1
  dsimp only at hpart
  rw [hpart]
  apply Set.mem_iUnion₂.mpr
  refine ⟨a, ha, ?_⟩
  have hy : x + triadicLatticePoint l a + triadicLatticePoint k b ∈
      (fun i ↦ (x + triadicLatticePoint l a) + triadicLatticePoint k i) '' (cellIndex d k l) :=
    ⟨b, hb, rfl⟩
  rw [grid_image_growth] at hy
  refine ⟨?_, hy.2⟩
  have hr := congrArg (fun S : Set (Vec d) ↦ (x + ·) '' S)
    (Prelim.range_latticePoint_add_eq hkl a)
  have hr' : Set.range (fun i ↦ x + triadicLatticePoint l a + triadicLatticePoint k i) =
      Set.range (fun i ↦ x + triadicLatticePoint k i) := by
    simpa only [← Set.range_comp', add_assoc] using hr
  exact hr' ▸ hy.1

/-- Averaging over a fine grid agrees with averaging first within each child cube. -/
theorem latticeAverage_growth_nested {k l m : ℤ} (hkl : k ≤ l) (hlm : l ≤ m)
    (x : Vec d) (f : Vec d → ℝ) :
    latticeAverage x l m (fun z ↦ latticeAverage z k l f) = latticeAverage x k m f := by
  classical
  let A := latticeCubeFinset d l m
  let B := latticeCubeFinset d k l
  let C := latticeCubeFinset d k m
  let F (a : Fin d → ℤ) := x + triadicLatticePoint l a
  let P (a : Fin d → ℤ) := B.image (fun b ↦ F a + triadicLatticePoint k b)
  let Q := C.image (fun b ↦ x + triadicLatticePoint k b)
  have hP (a : Fin d → ℤ) : (P a : Set (Vec d)) =
      Set.range (fun b ↦ x + triadicLatticePoint k b) ∩ cube (F a) l := by
    change (↑(B.image (fun b ↦ F a + triadicLatticePoint k b)) : Set (Vec d)) = _
    rw [Finset.coe_image, ← finite_grid_eq hkl, grid_image_growth]
    congr 1
    have hr := congrArg (fun S : Set (Vec d) ↦ (x + ·) '' S)
      (Prelim.range_latticePoint_add_eq hkl a)
    simpa only [← Set.range_comp', F, add_assoc] using hr
  obtain ⟨hu, hd⟩ := growth_grid_partition hkl hlm x
  have he : Q = A.biUnion P := by
    apply Finset.coe_injective
    change (↑(C.image (fun b ↦ x + triadicLatticePoint k b)) : Set (Vec d)) = _
    rw [Finset.coe_image, ← finite_grid_eq (hkl.trans hlm), grid_image_growth, Finset.coe_biUnion]
    change _ = ⋃ a ∈ (A : Set _), (P a : Set (Vec d))
    simpa only [A, ← finite_grid_eq hlm, hP] using hu
  have hd' : Set.PairwiseDisjoint (A : Set (Fin d → ℤ)) P := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    have h := hd (finite_grid_eq hlm ▸ ha) (finite_grid_eq hlm ▸ hb) hab
    have hf : Disjoint (P a : Set (Vec d)) (P b : Set (Vec d)) := by
      simpa only [hP, Function.onFun] using h
    exact Set.disjoint_left.mp hf hva hvb
  have hs : (∑ b ∈ C, f (x + triadicLatticePoint k b)) =
      ∑ a ∈ A, ∑ b ∈ B, f (F a + triadicLatticePoint k b) := by
    calc
      _ = ∑ v ∈ Q, f v := (Finset.sum_image (f := f) (grid_injective_growth x k).injOn).symm
      _ = ∑ a ∈ A, ∑ v ∈ P a, f v := by rw [he, Finset.sum_biUnion hd']
      _ = _ := Finset.sum_congr rfl fun a _ ↦
        Finset.sum_image (f := f) (grid_injective_growth (F a) k).injOn
  simp only [latticeAverage, finite_grid_eq hkl, finite_grid_eq hlm, finite_grid_eq (hkl.trans hlm),
    finsum_mem_coe_finset, Set.ncard_coe_finset]
  rw [← Finset.sum_div, div_div]
  have hcount : (C.card : ℝ) = (B.card : ℝ) * (A.card : ℝ) := by
    dsimp only [A, B, C]
    rw [latticeCubeFinset_card hkl, latticeCubeFinset_card hlm, latticeCubeFinset_card (hkl.trans hlm)]
    push_cast
    rw [← pow_add]
    congr 1
    omega
  change (∑ a ∈ A, ∑ b ∈ B, f (F a + triadicLatticePoint k b)) / (_ * _) =
    (∑ b ∈ C, f (x + triadicLatticePoint k b)) / _
  rw [hcount, hs]

end AZCondensed.Induction
