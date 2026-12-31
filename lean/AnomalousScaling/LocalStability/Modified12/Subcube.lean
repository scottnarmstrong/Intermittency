module

public import AnomalousScaling.LocalStability.Modified12.Subdivision
public import AnomalousScaling.Frozen.Defs.triadicSubcubes
import AnomalousScaling.Root.Moments.Subdivision
import AnomalousScaling.Prelim.Compare.OffGrid
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Geometry.TriadicCubeTranslation

/-!
# Subdivision inside the chain cube

Relates the stopped-tree indices in the frame of the initial subcube to the
triadic subcubes of the chain cube used in the exterior error estimate.
-/

public section

open Homogenization
open Algsuperdiff.Section4.Provider.Annular (mem_descendantsAtScale_originCube_iff)
open scoped Pointwise

namespace AnomalousScaling.LocalStability

/-- A candidate of the subdivision of an initial subcube belongs to the same grid in the chain cube. -/
theorem modified_candidate_mem_triadicSubcubes {d : ℕ} (W : Set (Vec d)) (L : ℤ)
    (x : Vec d) {j l : ℤ} (hj : j ≤ l) {z : Fin d → ℤ} (hz : z ∈ cellIndex d j l)
    (n : ℕ) {Q : TriadicCube d}
    (hQ : Q ∈ modifiedPatchCandidates W L
      (x + (3 : ℝ) ^ j • fun i ↦ (z i : ℝ)) (originCube d j) n) :
    translateSet (x + (3 : ℝ) ^ j • fun i ↦ (z i : ℝ)) (openCubeSet Q) ∈
      triadicSubcubes (1 : Mat d) x l (j - n) := by
  let c := x + (3 : ℝ) ^ j • fun i ↦ (z i : ℝ)
  have hk : j - (n : ℤ) ≤ j := by omega
  have hdepth := modifiedPatchCandidates_subset W L c (originCube d j) n hQ
  have hscale := scale_eq_sub_of_mem_descendantsAtDepth hdepth
  change Q.scale = j - (n : ℤ) at hscale
  have hdesc : Q ∈ descendantsAtScale (originCube d j) (j - n) := by
    rw [descendantsAtScale_eq_descendantsAtDepth (originCube d j) hk,
      show ((originCube d j).scale - (j - (n : ℤ))).toNat = n by
        change (j - (j - (n : ℤ))).toNat = n
        rw [sub_sub_cancel, Int.toNat_natCast]]
    exact hdepth
  apply (Root.rootSubcube_factor hk hj (1 : Mat d) x _).2
  refine ⟨z, hz, Q.index, ((mem_descendantsAtScale_originCube_iff hk Q).1 hdesc).2, ?_⟩
  rw [compare_rotCube_one, openCubeSet_eq_translateSet_originCube_of_triadicCube,
    translateSet_translateSet]
  have hshift : triadicCubeShift Q = (3 : ℝ) ^ (j - n) • fun i ↦ (Q.index i : ℝ) := by
    funext i
    simp [triadicCubeShift, cubeScaleFactor, hscale, mul_comm]
  rw [hscale, hshift, cube]
  ext y
  rw [mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub]
  rw [add_comm ((3 : ℝ) ^ (j - n) • fun i ↦ (Q.index i : ℝ))]

end AnomalousScaling.LocalStability
