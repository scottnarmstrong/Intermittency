module

public import AZCondensed.Frozen.Defs.latticeAverage
public import AZCondensed.Frozen.Defs.homogenizationAtom
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import AZCondensed.Prelim.Cubes.Geometry
public import Mathlib.LinearAlgebra.UnitaryGroup
import AZCondensed.Local.OneCube.HarmonicFlux
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice

/-! # The translated triadic instance of atom subadditivity -/

public section

open MeasureTheory Homogenization AZCondensed.Prelim
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal Pointwise

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

/-- On the triadic partition all weights in the countable partition
subadditivity coincide with the reciprocal number of cells. -/
theorem atom_le_latticeAverage_of_partition
    (e_atom_partition : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a → ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (I : Type) [Countable I] (P : I → Set (Vec d)),
        (∀ i, ∃ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (r : ℝ),
          0 < r ∧ P i = matVecMul R.1 '' axisCube x r) →
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
        (⋃ i, P i) =ᵐ[volume] cube z n →
        homogenizationAtom (cube z n) a σ ≤ ∑' i,
          (volume (P i)).toReal / (volume (cube z n)).toReal * homogenizationAtom (P i) a σ)
    (z : Vec d) (n c : ℤ) (hc : c ≤ n) (a : CoeffField d)
    (ha : IsUniformlyElliptic (cube z n) a) (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ)
    (hs : ∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) :
    homogenizationAtom (cube z n) a σ ≤
      latticeAverage z c n (fun y ↦ homogenizationAtom (cube y c) a σ) := by
  classical
  let I := cellIndex d c n
  have hc' : I.ncard ≠ 0 := by rw [ncard_cellIndex hc]; positivity
  have hI := Set.finite_of_ncard_ne_zero hc'
  let : Fintype I := hI.fintype
  let Q := originCube d n
  let R (i : I) : TriadicCube d := ⟨c, i.1⟩
  let P (i : I) := cube (z + triadicLatticePoint c i.1) c
  have hR (i : I) : R i ∈ descendantsAtScale Q c :=
    (mem_descendantsAtScale_originCube_iff hc _).2 ⟨rfl, i.2⟩
  have hRin : Function.Injective R := fun i j h ↦ Subtype.ext (congrArg TriadicCube.index h)
  have hshift (i : I) : triadicCubeShift (R i) + z = z + triadicLatticePoint c i.1 := by
    rw [add_comm]
    congr 1
    ext k
    exact mul_comm _ _
  have hP (i : I) : P i = translateSet z (openCubeSet (R i)) := by
    rw [translated_openCubeSet_eq_cube, hshift]
  have hGeom (i : I) : ∃ (O : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (r : ℝ),
      0 < r ∧ P i = matVecMul O.1 '' axisCube x r := by
    refine ⟨1, fun k ↦ (z + triadicLatticePoint c i.1) k - (3 : ℝ)^c / 2,
      (3 : ℝ)^c, by positivity, ?_⟩
    change P i = matVecMul (1 : Mat d) '' _
    simpa only [show matVecMul (1 : Mat d) = id from funext (fun x ↦ Matrix.one_mulVec x),
      Set.image_id] using Prelim.cube_eq_axisCube (z + triadicLatticePoint c i.1) c
  have hcl := descendantsAtScale_eq_descendantsAtDepth Q hc
  have hdisj : Pairwise (fun i j : I ↦ Disjoint (P i) (P j)) := by
    intro i j hij
    rw [hP, hP]
    apply Set.disjoint_left.2
    intro x hxi hxj
    exact Set.disjoint_left.1 (pairwiseDisjoint_openCubeSet_descendantsAtDepth Q (n-c).toNat
      (hcl ▸ hR i) (hcl ▸ hR j) (fun hh ↦ hij (hRin hh)))
      (mem_translateSet_iff_sub_mem.1 hxi) (mem_translateSet_iff_sub_mem.1 hxj)
  have hU : (⋃ i : I, cubeSet (R i)) = cubeSet Q := by
    rw [cubeSet_eq_iUnion_descendantsAtScale Q hc]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨R i, hR i, hi⟩
    · rintro ⟨S, hS, hxs⟩
      have hh := (mem_descendantsAtScale_originCube_iff hc S).1 hS
      have hr : R ⟨S.index, hh.2⟩ = S := by cases S; cases hh.1; rfl
      exact ⟨⟨S.index, hh.2⟩, hr.symm ▸ hxs⟩
  have hUae : (⋃ i : I, openCubeSet (R i)) =ᵐ[volume] openCubeSet Q := by
    have hh := ae_all_iff.2 (fun i : I ↦ cubeSet_ae_eq_openCubeSet (R i))
    filter_upwards [hh, cubeSet_ae_eq_openCubeSet Q] with x hx hq
    rw [← hq, ← hU]
    apply propext
    simp only [Set.mem_iUnion]
    exact exists_congr fun i ↦ iff_of_eq (hx i).symm
  let T (x : Vec d) := x - z
  have hmp : MeasurePreserving T volume volume := by
    simpa only [T, sub_eq_add_neg] using measurePreserving_add_right volume (-z)
  have hT : (⋃ i : I, P i) =ᵐ[volume] cube z n := by
    have hh : ∀ᵐ x ∂volume, T x ∈ (⋃ i : I, openCubeSet (R i)) ↔ T x ∈ openCubeSet Q :=
      ae_of_ae_map hmp.measurable.aemeasurable (by
        rw [hmp.map_eq]
        exact hUae.mono fun _ hx ↦ iff_of_eq hx)
    filter_upwards [hh] with x hx
    apply propext
    simpa only [Set.mem_iUnion, hP, mem_translateSet_iff_sub_mem, T, cube,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, Q] using hx
  have hvol (i : I) : (volume (P i)).toReal / (volume (cube z n)).toReal = (I.ncard : ℝ)⁻¹ := by
    dsimp only [P, I]
    rw [Prelim.volume_cube_toReal, Prelim.volume_cube_toReal, ← div_pow,
      ← zpow_sub₀ three_pos.ne', ncard_cellIndex hc, Nat.cast_pow, Nat.cast_ofNat]
    rw [show c-n = -((n-c).toNat : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow, ← pow_mul,
      Nat.mul_comm d]
  have h := e_atom_partition z n a ha ν σ hν hσ hs I P hGeom hdisj hT
  simp_rw [hvol] at h
  rw [tsum_fintype, ← Finset.mul_sum] at h
  refine h.trans_eq ?_
  unfold latticeAverage
  rw [div_eq_inv_mul]
  congr 1
  change (∑ i : I, homogenizationAtom (P i) a σ) = _
  rw [← finsum_eq_sum_of_fintype]
  have hsum := finsum_set_coe_eq_finsum_mem
    (f := fun i ↦ homogenizationAtom (cube (z + triadicLatticePoint c i) c) a σ) I
  exact hsum

end AZCondensed.Local.OneCube
