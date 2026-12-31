module

public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Frozen.Section24.UnitCubeMultiscale.Lambda.UnitCubeLambda
public import Algsuperdiff.Frozen.Section24.UnitCubeMultiscale.HomogenizationError.UnitCubeHomogenizationError
import Algsuperdiff.Section3.Provider.Multiscale.JCarrierRescale
import Algsuperdiff.Section4.Provider.Annular.ErrorTransport
import Homogenization.Internal.Ch02.Adapters

/-!
# Transport of the coarse response and gauges to the unit cube

The coefficient transport used to apply the ABK26 response estimates in
AZ §5.4, source lines 188 and 196.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section3.Provider.BadEvents (dilateCube_neg_originCube lambdaSq_originCube_dilate)
open Algsuperdiff.Section3.Provider.Multiscale (responseJ_originCube_dilate)
open Algsuperdiff.Section4.Provider.Annular (unitCubeHomogenizationError_dilatedFamily)
open Homogenization.Internal.Ch02 (book_responseJ_eq_ResponseJ)

namespace AnomalousScaling

variable {d : ℕ}

/-- The pullback of a coefficient to the unit cube preserves the directional
response, lower ellipticity and homogenization error under the stated changes of coordinates. -/
theorem exists_unitCube_coeffOn_rotCube [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) :
    ∃ b : CoeffOn (cubeDomain (originCube d 0)),
      b.toCoeffField =ᵐ[volume.restrict (openCubeSet (originCube d 0))]
        (fun y ↦ rigidPull R x a ((3 : ℝ) ^ l • y)) ∧
      (∀ p q : Vec d, ResponseJ (rotCube R x l) p q a =
        responseJ (cubeDomain (originCube d 0)) b
          (matVecMul (matTranspose R) p) (matVecMul (matTranspose R) q)) ∧
      (∀ s q, lowerEllipticity s q R x l a = unitCubeLambda s q b) ∧
      (∀ s p q σ, homogError s p q R x l a σ =
        unitCubeHomogenizationError s p q b (σ • (1 : Mat d))) := by
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  let G := TriadicCoeffFamily.dilate (-l) F
  let b := G.coeffOn (originCube d 0)
  have he := (TriadicCoeffFamily.isDilation_dilate (-l) F (originCube d l)).coeff_ae_eq
  rw [dilateCube_neg_originCube] at he
  have hp := eventuallyEq_comp_undilate_of_ae_eq (-l) hF
  rw [dilateCube_neg_originCube] at hp
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · have hcomp (y : Vec d) : undilateVec (-l) y = (3 : ℝ) ^ l • y := by
      rw [undilateVec, triadicDilationFactor, zpow_neg, inv_inv]
    exact he.trans (hp.mono fun y hy ↦ by simpa only [dilateCoeffField_apply, hcomp] using hy)
  · intro p q
    rw [rotCube, cube, responseJ_image_rigid hR]
    rw [responseJ_originCube_dilate F l, book_responseJ_eq_ResponseJ]
    exact (responseJ_congr_ae hF _ _).symm
  · intro s q
    rw [lowerEllipticity_eq hF, unitCubeLambda_characterization s q b G (CoeffOn.AEEq.refl _)]
    exact (lambdaSq_originCube_dilate F l s q).symm
  · intro s p q σ
    rw [homogError_eq hF, unitCubeHomogenizationError_dilatedFamily]

end AnomalousScaling
