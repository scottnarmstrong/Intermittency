module

public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Prelim.HomogDet.Energy
import Algsuperdiff.Section3.Provider.CoarseEllipticity.DoubledCoarsePoincare
import Homogenization.Book.Ch02.Theorems.CoarseGrainingEstimates
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-!
# Mean gradient bound for *The intermittent field*

The mean gradient of an unforced solution on a translated cube is controlled by its
averaged energy and the inverse coarse-grained lower ellipticity.
-/

public section

open MeasureTheory Homogenization Homogenization.Book
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section3.Provider.CoarseEllipticity (variationEnergyValue_nonneg)

namespace AnomalousScaling.Exports

/-- ABK26 (2.18) and (2.52) (*The intermittent field* 05:28): the mean gradient of a solution
without forcing. -/
theorem vecNormSq_volumeAverageVec_grad_le {d : ℕ} [NeZero d] {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube 1 x l) a) (w : H1Function (rotCube 1 x l))
    (hw : IsDivFormWeakSolutionOn a (rotCube 1 x l) w 0) {t : ℝ} (ht : 0 < t) :
    vecNormSq (volumeAverageVec (rotCube 1 x l) w.grad) ≤
      (lowerEllipticity t (.finite 2) 1 x l a)⁻¹ *
        volumeAverage (rotCube 1 x l) fun p ↦ vecDot (w.grad p) (matVecMul (a p) (w.grad p)) := by
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  let Q := originCube d l
  let v := forcedCubeSolutionRigidPull hR hF hw
  let u := v.toH1
  let W : Ch02.Solution (Ch02.cubeDomain Q) (F.coeffOn Q) :=
    ⟨u, ⟨⟨u, rfl⟩, fun φ ↦ by
      simpa only [rigidPullVec, Pi.zero_apply, matVecMul_zero, neg_zero,
        vecDot_zero_left, integral_zero] using v.weakSolution φ⟩⟩
  have hAvg : Ch02.averageGradient (Ch02.cubeDomain Q) (F.coeffOn Q) W =
      volumeAverageVec (rotCube 1 x l) w.grad := by
    have hmem : MemVectorL2 (rotCube 1 (x + 0) l) w.grad := by
      rw [add_zero]
      exact w.grad_memVectorL2
    have h := volumeAverageVec_rigidPullVec hR x 0 l hmem
    rw [add_zero, cube_zero_eq] at h
    change volumeAverageVec (openCubeSet Q) u.grad = _
    have hgrad : u.grad = rigidPullVec 1 x w.grad :=
      funext (H1Function.rigidPull_grad hR x l w)
    rw [hgrad, h, show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one]
    exact Matrix.one_mulVec _
  have hEnergy : Ch02.variationEnergyValue (Ch02.cubeDomain Q) (F.coeffOn Q) W =
      volumeAverage (rotCube 1 x l) (fun p ↦ vecDot (w.grad p) (matVecMul (a p) (w.grad p))) := by
    have hpre := preimage_rigid_rotCube hR x 0 l
    rw [add_zero, cube_zero_eq] at hpre
    have h := localizedCoeffEnergyValue_rigidPull hR hF w hpre.subset
    rw [hpre] at h
    exact h
  have hBound := Ch02.vecNormSq_averageGradient_le_matrixNorm_sigmaStarInvCoarse_mul_variationEnergyValue
    (Ch02.cubeDomain Q) (F.coeffOn Q) W
  have hEllip := Ch02.oneCube_sigmaStarInv_le_lambdaSq_finite_inv Q F ht (by norm_num : (1 : ℝ) ≤ 2)
  have h := hBound.trans (mul_le_mul_of_nonneg_right hEllip (variationEnergyValue_nonneg _ _ W))
  rw [hAvg, hEnergy] at h
  rw [lowerEllipticity_eq hF]
  exact h

end AnomalousScaling.Exports
