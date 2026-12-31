module

public import SpontaneousStochasticity.Energygood.OverlapAverages
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
import Homogenization.Deterministic.WeakNormInterfaces.Localization

/-! # The aligned negative-gradient depth averages -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory
open scoped ENNReal

private theorem overlap_cubeAverageVec_translate {d : ℕ} {R T : TriadicCube d}
    {z : Vec d} (hscale : T.scale = R.scale) (hset : cubeSet T = translateSet z (cubeSet R))
    (G : Vec d → Vec d) :
    cubeAverageVec R (fun x => G (x + z)) = cubeAverageVec T G := by
  funext i
  change (cubeVolume R)⁻¹ * (∫ x in cubeSet R, G (x + z) i) =
    (cubeVolume T)⁻¹ * (∫ x in cubeSet T, G x i)
  rw [setIntegral_comp_addRight_translateSet z (cubeSet R) (fun x => G x i), ← hset]
  have hv : cubeVolume T = cubeVolume R := by
    unfold cubeVolume cubeScaleFactor
    rw [hscale]
  rw [hv]

/-- At each positive local depth the overlapping grid uses the original
triadic cells. The center average therefore costs at most the overlap
multiplicity. -/
theorem block_overlap_negative_depth_average_le {d : ℕ} (Q : TriadicCube d) (j l : ℕ)
    (G : Vec d → Vec d) :
    ScalarOverlap.centersAverage Q j (fun S =>
      cubeBesovNegativeVectorDepthAverage (originCube d (S.scale + 1))
        (fun x => G (x + triadicCubeShift S)) (l + 1)) ≤
      (3 : ℝ) ^ d * cubeBesovNegativeVectorDepthAverage Q G (j + 1 + l) := by
  let g := fun T => vecNormSq (cubeAverageVec T G)
  refine (ScalarOverlap.centersAverage_le_centersAverage Q j ?_).trans
    (block_overlap_descendants_average_le Q j l g (fun _ => vecNormSq_nonneg _))
  intro S hS
  have he (R : TriadicCube d)
      (hR : R ∈ descendantsAtDepth (originCube d (S.scale + 1)) (l + 1)) :
      cubeAverageVec R (fun x => G (x + triadicCubeShift S)) =
        cubeAverageVec (translateCube (fun i => (3 : ℤ) ^ l * S.index i) R) G :=
    overlap_cubeAverageVec_translate (R := R) (T := translateCube (fun i => (3 : ℤ) ^ l * S.index i) R)
      rfl (block_overlap_descendant_translates l hS hR).2 G
  unfold cubeBesovNegativeVectorDepthAverage descendantsAverage
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by positivity))
  apply Finset.sum_le_sum
  intro R hR
  rw [he R hR]

/-- At depth zero the shifted overlap root average is bounded by the
average of the squares over its first ordinary subpartition. -/
theorem block_overlap_negative_depth_zero_le {d : ℕ} (R : TriadicCube d) (G : Vec d → Vec d)
    (hG : MemLp G 2 (normalizedCubeMeasure R)) :
    cubeBesovNegativeVectorDepthAverage R G 0 ≤ cubeBesovNegativeVectorDepthAverage R G 1 := by
  change descendantsAverage R 0 (fun T => vecNormSq (cubeAverageVec T G)) ≤ _
  rw [descendantsAverage]
  simp only [descendantsAtDepth, Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton]
  exact vecNormSq_cubeAverageVec_le_descendantsAverage_vecNormSq_cubeAverageVec_one_of_memLp R G hG

end SpontaneousStochasticity.Energygood
