module

public import Homogenization.Geometry.TriadicCube
public import Mathlib.LinearAlgebra.UnitaryGroup
import Homogenization.Geometry.OriginCubeBoundaryPush

/-!
# Cubes and rotated cubes are domains

The paper takes `U` to be a nonempty bounded open set; its cubes `x + □_l` and the rotated cubes
`R(x + □_l)`, `R ∈ O(d)`, are such sets.

Adapted from `AnomalousScaling/Model/Basic/Domains.lean`. -/

public section

open Homogenization
open scoped Pointwise

namespace AZCondensed.Model

variable {d : ℕ}

/-- The cube `x + □_l` is a nonempty bounded open set. -/
theorem cube_isDomain (x : Vec d) (l : ℤ) :
    IsOpen (x +ᵥ openCubeSet (originCube d l)) ∧
      Bornology.IsBounded (x +ᵥ openCubeSet (originCube d l)) ∧
      (x +ᵥ openCubeSet (originCube d l)).Nonempty := by
  refine ⟨(isOpen_openCubeSet _).vadd x, (isBounded_openCubeSet _).vadd x,
    Set.Nonempty.vadd_set ⟨0, ?_⟩⟩
  rw [mem_openCubeSet_originCube_iff]
  intro i
  have h : (0 : ℝ) < 3 ^ l := zpow_pos (by norm_num) l
  exact ⟨by simpa using h, by simpa using h⟩

/-- The rotated cube `R(x + □_l)`, `R ∈ O(d)`, is a nonempty bounded open set. -/
theorem rotCube_isDomain {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (l : ℤ) :
    IsOpen (matVecMul R '' (x +ᵥ openCubeSet (originCube d l))) ∧
      Bornology.IsBounded (matVecMul R '' (x +ᵥ openCubeSet (originCube d l))) ∧
      (matVecMul R '' (x +ᵥ openCubeSet (originCube d l))).Nonempty := by
  obtain ⟨hopen, hbdd, hne⟩ := cube_isDomain x l
  let e := (Matrix.UnitaryGroup.toLinearEquiv ⟨R, hR⟩).toContinuousLinearEquiv
  have he : matVecMul R = e := rfl
  rw [he]
  exact ⟨e.toHomeomorph.isOpenMap _ hopen,
    (NormedSpace.isVonNBounded_iff ℝ).1
      (((NormedSpace.isVonNBounded_iff ℝ).2 hbdd).image (e : Vec d →L[ℝ] Vec d)),
    hne.image _⟩

end AZCondensed.Model
