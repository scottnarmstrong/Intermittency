module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Root.ExpB.Children
import Homogenization.Internal.Ch02.Adapters
import Homogenization.CoarseGraining.Translation
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationFluctuationStationarity

/-! # The inverse ellipticity comparison for rotated children -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 hiding sigmaStarInvCoarse
open Homogenization.Internal.Ch02
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence

namespace AnomalousScaling.Root

private theorem root_sigmaStarInvCoarse_congr {d : ℕ} {S : Set (Vec d)} {a b : CoeffField d}
    (h : a =ᵐ[volume.restrict S] b) : sigmaStarInvCoarse S a = sigmaStarInvCoarse S b := by
  ext i j
  simp only [sigmaStarInvCoarse, Homogenization.sigmaStarInvEntry, responseJ_congr_ae h]

private theorem root_lowerEllipticity_child_eq {d : ℕ} [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    {F : TriadicCoeffFamily d} (hF : IsFamilyOn F l (rigidPull R x a))
    {U : TriadicCube d} (hU : U ∈ childCubes (originCube d l))
    (ha : IsUniformlyElliptic (rotCube R (x + triadicCubeShift U) U.scale) a) :
    lowerEllipticity (1 / 8) (.finite 2) R (x + triadicCubeShift U) U.scale a =
      lambdaSq U (1 / 8) (.finite 2) F := by
  obtain ⟨G, hG⟩ := exists_isFamilyOn_rigidPull hR ha
  rw [lowerEllipticity_eq hG, eq_translateCube_originCube_of_scale (T := U) rfl]
  symm
  refine lambdaSq_translateCube_of_coarseSigmaStarInvMatrixNorm F G U.index _ _ _ ?_
  intro n S hS
  have hn : U.scale - (n : ℤ) ≤ U.scale := sub_le_self _ (Int.natCast_nonneg n)
  have hscale : S.scale = U.scale - (n : ℤ) := descendant_scale_eq_of_mem_descendantsAtScale hS
  let T := translateCube (descendantTranslationShift n U.index) S
  let y := triadicCubeShift U
  have hshift : openCubeSet T = translateSet y (openCubeSet S) := by
    rw [show openCubeSet T = openCubeSet (translateCube (descendantTranslationShift n U.index) S)
      from rfl, openCubeSet_translateCube_eq_translateSet,
      descendantTranslationShift_physical U.index n U.scale hscale]
    rfl
  have hTU : T ∈ descendantsAtScale U (U.scale - (n : ℤ)) := by
    conv in (descendantsAtScale U _) =>
      arg 1
      rw [eq_translateCube_originCube_of_scale (T := U) rfl]
    rw [descendantsAtScale_translateCube _ _ (show U.scale - (n : ℤ) ≤
        (originCube d U.scale).scale from hn)]
    have hidx : ((originCube d U.scale).scale - (U.scale - (n : ℤ))).toNat = n := by
      change (U.scale - (U.scale - (n : ℤ))).toNat = n
      simp
    rw [hidx]
    exact Finset.mem_image.2 ⟨S, hS, rfl⟩
  have hUl : U.scale ≤ l := by
    have := child_scale_of_mem_childCubes hU
    change U.scale = l - 1 at this
    omega
  have hUl' : U ∈ descendantsAtScale (originCube d l) U.scale := by
    rw [descendantsAtScale_eq_descendantsAtDepth _ hUl,
      show ((originCube d l).scale - U.scale).toNat = 1 by
        have := child_scale_of_mem_childCubes hU
        change U.scale = l - 1 at this
        change (l - U.scale).toNat = 1
        omega, descendantsAtDepth_one]
    exact hU
  have hFt := hF.coeffOn_aeeq (hn.trans hUl) (mem_descendantsAtScale_trans hUl' hTU)
  have hGs := hG.coeffOn_aeeq hn hS
  change matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain T) (F.coeffOn T)) =
    matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain S) (G.coeffOn S))
  rw [book_sigmaStarInvCoarse_eq_sigmaStarInvCoarse, book_sigmaStarInvCoarse_eq_sigmaStarInvCoarse]
  change matrixNorm (sigmaStarInvCoarse (openCubeSet T) _) =
    matrixNorm (sigmaStarInvCoarse (openCubeSet S) _)
  rw [root_sigmaStarInvCoarse_congr hFt, root_sigmaStarInvCoarse_congr hGs, hshift,
    sigmaStarInvCoarse_translateSet_eq_translateCoeffField]
  congr 2
  funext z
  change R.transpose * a (matVecMul R ((z + y) + x)) * R =
    R.transpose * a (matVecMul R (z + (x + y))) * R
  rw [add_right_comm z y x, add_assoc]

/-- The factor (1+3^d) in the children inequality for an arbitrary rotated parent cube. -/
theorem root_lowerEllipticity_inv_le_children {d : ℕ} [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) :
    (lowerEllipticity (1 / 8) (.finite 2) R x l a)⁻¹ ≤
      (1 + (3 : ℝ) ^ d) * finsetSupReal (childCubes (originCube d l))
        (fun U ↦ (lowerEllipticity (1 / 8) (.finite 2) R (x + triadicCubeShift U) U.scale a)⁻¹) := by
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  rw [lowerEllipticity_eq hF]
  refine (root_lambda_inv_le_children _ F).trans ?_
  refine mul_le_mul_of_nonneg_left (le_of_eq (finsetSupReal_congr _ fun U hU ↦ ?_)) (by positivity)
  have hUm : U ∈ descendantsAtDepth (originCube d l) 1 := by rwa [descendantsAtDepth_one]
  have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hUm
  have hsub' : rotCube R (x + triadicCubeShift U) U.scale ⊆ rotCube R x l := by
    have hc : openCubeSet U = translateSet (triadicCubeShift U) (openCubeSet (originCube d U.scale)) :=
      openCubeSet_eq_translateSet_originCube_of_triadicCube U
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨_, ⟨triadicCubeShift U + z, hsub (hc ▸ ?_), (add_assoc x (triadicCubeShift U) z).symm⟩, rfl⟩
    exact (mem_translateSet_iff_sub_mem).2 (by simpa [add_comm (triadicCubeShift U) z] using hz)
  have hchild : IsUniformlyElliptic (rotCube R (x + triadicCubeShift U) U.scale) a := by
    obtain ⟨hm, lam, hlam, hae⟩ := ha
    have hμ := Measure.restrict_mono hsub' (le_refl volume)
    exact ⟨fun i j ↦ (hm i j).mono_measure hμ, lam, hlam, ae_mono hμ hae⟩
  rw [root_lowerEllipticity_child_eq hR hF hU hchild]

end AnomalousScaling.Root
