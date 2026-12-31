module

public import AZCondensed.Homogenization.Inputs.CutoffObservables
public import AZCondensed.Frozen.Defs.coarseShellAverage
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShiftCutoff
import Algsuperdiff.Section4.Support.FluxCorrectedRepresentative
import Homogenization.Geometry.Translation

/-! # The translated flux-corrected cutoff observable -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped Pointwise

namespace AZCondensed

variable {d : ℕ}

private theorem volumeAverageMat_cube_translate (z : Vec d) (m : ℤ)
    (a : CoeffField d) :
    volumeAverageMat (cube z m) a =
      volumeAverageMat (openCubeSet (originCube d m)) (translateCoeffField z a) := by
  have he : cube z m = translateSet z (openCubeSet (originCube d m)) := by
    ext x
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_translateSet_iff_sub_mem]
    simp only [vadd_eq_add, sub_eq_add_neg, add_comm (-z) x]
  ext i j
  simp only [he, volumeAverageMat, volumeAverage, volume_translateSet_eq, translateCoeffField]
  congr 1
  exact (setIntegral_comp_addRight_translateSet z (openCubeSet (originCube d m))
    (fun x ↦ a x i j)).symm

/-- The averaged correction commutes with translation, so the exact centered
error is measurable through the ABK representative on the origin cube. -/
theorem aemeasurable_centered_cutoff_error (M : ABKModel d) (z : Vec d) (m L : ℤ)
    (hmL : m ≤ L) {s : ℝ} (hs : 0 < s) :
    AEMeasurable (fun ω ↦ homogenizationError z m s
      (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
      (sigmaBar M m)) M.P.toMeasure := by
  let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  let Q := originCube d m
  let F := fluxCorrectedErrorRepresentative M L m ⟨s, hs⟩
  have hF := measurable_fluxCorrectedErrorRepresentative M L m ⟨s, hs⟩
  obtain ⟨T, hT, hcut⟩ := exists_cutoff_sample_translate M z
  refine (hF.comp hT.measurable).aemeasurable.congr ?_
  filter_upwards [hcut, ae_lowerTailGood M, hT.quasiMeasurePreserving.ae
    (fluxCorrectedError_ae_eq_representative M L m ⟨s, hs⟩)] with ω hω hgood hrep
  have hh : coarseShellAverage z m L ω = fluxIncrementAverage M L m Q (T ω) := by
    rw [coarseShellAverage, min_eq_left hmL, volumeAverageMat_cube_translate]
    unfold fluxIncrementAverage
    congr 1
    funext x
    have hc (j : ℤ) := congrFun (hω j) x
    rw [← hc L, ← hc m]
    change finiteShellIncrement ω m L (x + z) =
      coeffField M.nu L ω (x + z) - coeffField M.nu m ω (x + z)
    simp only [coeffField, dite_eq_left hgood]
    rw [coefficientCutoff_sub_coefficientCutoff, cutoff_sub_cutoff_eq_finiteShellIncrement _ hmL]
  have htrans : translateCoeffField z
      (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω) =
      (fluxCorrectedRegField M L m Q (T ω)).toFun := by
    funext x
    rw [fluxCorrectedRegField_apply, fluxCorrectedField_apply, ← hh, ← congrFun (hω L) x]
    rfl
  change F (T ω) = _
  rw [error_translate, htrans]
  have hEq := centered_error_eq_errorOnCube m hs (Annealed.sigmaBar M m)
    (fluxCorrectedRegField M L m Q (T ω)) (fluxCorrectedCoeffFamily M L m Q (T ω))
    M.nu_pos (fun x ↦ by
      rw [fluxCorrectedRegField_apply, symmPart_fluxCorrectedField_eq]) (fun _ ↦ rfl)
  exact hrep.symm.trans ((fluxCorrectedError_characterization M L m s (T ω)).trans hEq.symm)

end AZCondensed
