module

public import AZCondensed.Frozen.Defs.latticeAverage
public import AZCondensed.Prelim.Fractional.Besov
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.NormalizedEnergy
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Algsuperdiff.Section3.Provider.CoarseEllipticity.DoubledPairingResponse
import Algsuperdiff.Section5.Support.CubeCarrier
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Besov.Localization
import Homogenization.CoarseGraining.ResponseIdentities.Existence

/-! Energy and negative Besov norms on the cells of the Poisson partition. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

private theorem shellB_norm_sq_eq_cubeAverage (z : Vec d) (R : TriadicCube d)
    (G : Vec d → Vec d) :
    vectorNormalizedL2On (translateSet z (openCubeSet R)) G ^ 2 =
      cubeAverage R (fun y ↦ vecNormSq (G (y + z))) := by
  rw [vectorNormalizedL2On, normalizedL2On_sq]
  simp only [euclideanNorm_sq]
  rw [Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]
  have h := volumeAverage_cubeSet_eq_cubeAverage R (fun y ↦ vecNormSq (G (y + z)))
  rw [ScalarCanonicalMaximizer.volumeAverage_cubeSet_eq_openCubeSet_of_triadicCube] at h
  exact h

private theorem shellB_cube_lattice_eq (z : Vec d) (L : ℤ) (j : Fin d → ℤ) :
    cube (z + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)) L =
      translateSet z (openCubeSet (latticeCube L j)) := by
  change cubeSetAt (z + (3 : ℝ) ^ L • fun a ↦ (j a : ℝ)) L = _
  rw [cubeSetAt_eq_translateSet,
    openCubeSet_eq_translateSet_originCube_of_triadicCube (latticeCube L j),
    translateSet_translateSet]
  congr 1
  funext a
  change z a + (3 : ℝ) ^ L * (j a : ℝ) = (j a : ℝ) * (3 : ℝ) ^ L + z a
  ring

/-- The arithmetic mean of normalized squared energies on the cutoff cells
equals the normalized squared energy on the parent. -/
theorem latticeAverage_vector_energy (z : Vec d) (k L : ℤ) (hLk : L ≤ k)
    (G : Vec d → Vec d) (hG : MemVectorL2 (cube z k) G) :
    latticeAverage z L k (fun y ↦ vectorNormalizedL2On (cube y L) G ^ 2) =
      vectorNormalizedL2On (cube z k) G ^ 2 := by
  classical
  let R := originCube d k
  let F := fun y ↦ G (y + z)
  have hz : cube z k = translateSet z (openCubeSet R) := cubeSetAt_eq_translateSet z k
  have hF : MemVectorL2 (cubeSet R) F := by
    rw [MemVectorL2, volumeMeasureOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact memVectorL2_comp_addRight_of_memVectorL2_translateSet (z := z) (hz ▸ hG)
  have hint : IntegrableOn (fun y ↦ vecNormSq (F y)) (cubeSet R) :=
    integrableOn_vecDot_of_memVectorL2 hF hF
  have H := cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn R (k - L).toNat _ hint
  unfold descendantsAverage at H
  rw [show descendantsAtDepth R (k - L).toNat = descendantsAtScale R L from
    (descendantsAtScale_eq_descendantsAtDepth R hLk).symm] at H
  have hset : cellIndex d L k = (latticeCubeFinset d L k : Set (Fin d → ℤ)) := by
    ext j
    exact (mem_latticeCubeFinset_iff hLk j).symm
  rw [hz, shellB_norm_sq_eq_cubeAverage, H, latticeAverage, hset, finsum_mem_coe_finset,
    Set.ncard_coe_finset]
  dsimp only [R, F]
  rw [descendantsAtScale_originCube_eq_image hLk, Finset.card_image_of_injective _ (latticeCube_injective _),
    Finset.sum_image (fun _ _ _ _ h ↦ latticeCube_injective _ h)]
  simp_rw [shellB_cube_lattice_eq, shellB_norm_sq_eq_cubeAverage, div_eq_mul_inv, mul_comm]

/-- The negative Besov norm depends only on the almost-everywhere class
on the cube on which it is evaluated. -/
theorem besovNegNorm_congr_ae (s : ℝ) (z : Vec d) (m : ℤ) {f g : Vec d → Vec d}
    (h : f =ᵐ[volume.restrict (cube z m)] g) :
    Prelim.besovNegNorm s z m f = Prelim.besovNegNorm s z m g := by
  let R := originCube d m
  have hz : cube z m = translateSet z (openCubeSet R) := cubeSetAt_eq_translateSet z m
  have hh : (fun y ↦ f (y + z)) =ᵐ[volume.restrict (cubeSet R)] (fun y ↦ g (y + z)) := by
    rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    rw [hz] at h
    exact (measurePreserving_addRight_restrict_translateSet z (openCubeSet R)).quasiMeasurePreserving.ae_eq_comp h
  unfold Prelim.besovNegNorm
  have hdepth (j : ℕ) :=
    Algsuperdiff.Section3.Provider.CoarseEllipticity.cubeBesovNegativeVectorDepthAverage_congr_ae R j hh
  dsimp only [R] at hdepth
  simp_rw [hdepth]

/-- Changing the sign of a flux leaves its negative Besov norm unchanged. -/
theorem besovNegNorm_neg (s : ℝ) (z : Vec d) (m : ℤ) (f : Vec d → Vec d) :
    Prelim.besovNegNorm s z m (-f) = Prelim.besovNegNorm s z m f := by
  have h (R : TriadicCube d) :
      cubeAverageVec R (fun y ↦ (-f) (y + z)) = -cubeAverageVec R (fun y ↦ f (y + z)) := by
    funext a
    unfold cubeAverageVec cubeAverage
    simp only [Pi.neg_apply, integral_neg, mul_neg]
  simp only [Prelim.besovNegNorm, cubeBesovNegativeVectorDepthAverage, descendantsAverage, h,
    ← euclideanNorm_sq, euclideanNorm_neg]

end AZCondensed.Local
