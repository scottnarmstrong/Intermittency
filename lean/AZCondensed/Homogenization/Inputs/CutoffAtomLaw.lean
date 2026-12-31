module

public import AZCondensed.Homogenization.Inputs.CutoffObservables
import Algsuperdiff.Section3.Observable.CutoffHomogenizationErrorRepresentative
import Homogenization.Geometry.TriadicCubeTranslation

/-! # The law of cutoff atoms at translated cubes -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Observable
open scoped ENNReal Pointwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

theorem aemeasurable_cutoff_block_atom (M : ABKModel d) (L : ℤ)
    (Q : TriadicCube d) (σ : PositiveScalar) :
    AEMeasurable (fun ω ↦ normalizedBlockResponseMax Q
      (coefficientCutoffTriadicCoeffFamily M L ω) (isotropicComparatorMatrix σ))
      (cutoffSampleLaw M).toMeasure :=
  (measurable_cutoffNormalizedBlockResponseRepresentative M L Q
    (isotropicComparatorMatrix σ)).aemeasurable.congr
    (ae_normalizedBlockResponseMax_cutoff_eq_representative M L Q
      (isotropicComparatorMatrix σ)).symm

/-- All translated cutoff atoms have the same moments as the original-law centered atom. -/
theorem cutoff_block_atom_lintegral (M : ABKModel d) (L : ℤ)
    (Q : TriadicCube d) (σ : PositiveScalar) (p : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (normalizedBlockResponseMax Q
      (coefficientCutoffTriadicCoeffFamily M L ω) (isotropicComparatorMatrix σ)) ^ p
      ∂(cutoffSampleLaw M).toMeasure) =
    ∫⁻ ω, ENNReal.ofReal (homogenizationAtom (cube 0 Q.scale)
      (coeffField M.nu L ω) σ) ^ p ∂M.P.toMeasure := by
  let z := triadicCubeShift Q
  let S := translateCutoffSample z
  have hS : MeasurePreserving S (cutoffSampleLaw M).toMeasure
      (cutoffSampleLaw M).toMeasure :=
    ⟨measurable_translateCutoffSample z, map_translateCutoffSample_cutoffSampleLaw M z⟩
  let F : CutoffSample d → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
    (normalizedBlockResponseMax (originCube d Q.scale)
      (coefficientCutoffTriadicCoeffFamily M L ω) (isotropicComparatorMatrix σ)) ^ p
  have hF : AEMeasurable F (cutoffSampleLaw M).toMeasure :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_cutoff_block_atom M L _ σ)).pow_const p
  have hmap := lintegral_map' (f := F) (show AEMeasurable F
    (Measure.map S (cutoffSampleLaw M).toMeasure) by rw [hS.map_eq]; exact hF)
    hS.measurable.aemeasurable
  rw [hS.map_eq] at hmap
  have he : MeasurableEmbedding (Subtype.val : CutoffSample d → _) :=
    MeasurableEmbedding.subtype_coe (measurableSet_lowerTailGoodSet d)
  rw [← map_cutoffSampleLaw_val M, he.lintegral_map]
  calc
    _ = ∫⁻ ω, F (S ω) ∂(cutoffSampleLaw M).toMeasure := by
      apply lintegral_congr
      intro ω
      dsimp only [F]
      rw [← cutoff_atom_block M L ω, ← cutoff_atom_block M L (S ω),
        openCubeSet_eq_translateSet_originCube_of_triadicCube, atom_translate]
      congr 2
    _ = ∫⁻ ω, F ω ∂(cutoffSampleLaw M).toMeasure := hmap.symm
    _ = _ := by
      apply lintegral_congr
      intro ω
      dsimp only [F]
      rw [coeffField, dite_eq_left ω.2, ← cutoff_atom_block M L ω]
      rw [cube, zero_vadd]

end AZCondensed
