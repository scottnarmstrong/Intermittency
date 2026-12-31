module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Weighted.BaseEvent.Events
public import AnomalousScaling.Frozen.Defs.cutoffSum
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section4.Support.FluxCorrectedRepresentative
import Algsuperdiff.Section4.Provider.ExcessDecay.GoodEventCaps
import Homogenization.Book.Ch01.Theorems.NormScaling
import Algsuperdiff.Section3.Provider.Stream.TranslatedTransport

/-!
# Error of the centered cutoff at a local scale

The left side of AZ Lemma `l.wt.base`, proof Step 3 (08:363), read in the
coordinates of the window, agrees with the literal flux-corrected error of ABK26.
-/

public section

open MeasureTheory Homogenization Homogenization.Book
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Cutoff
open scoped Pointwise ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ}

private theorem base_cube_translateSet (z : Vec d) (i : ℤ) :
    cube z i = translateSet z (openCubeSet (originCube d i)) := by
  ext y
  rw [cube, mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub]

private theorem rigidPull_cutoff_sub_average_eq (M : ABKModel d) (L i : ℤ)
    (z : Vec d) (η : CutoffSample d) :
    rigidPull 1 z (fun x ↦ coeffField M.nu L η.1 x -
      volumeAverageMat (cube z i) (fun y ↦ cutoffSum L η.1 y - cutoffSum i η.1 y)) =
      fluxCorrectedField M L i (originCube d i) (translateCutoffSample z η) := by
  funext x
  have hcut (j : ℤ) : cutoffSum j η.1 = ⇑(cutoff j η) := by
    rw [cutoffSum, dite_eq_left η.property]
  have hcoeff : coeffField M.nu L η.1 = coefficientCutoff M.nu L η := by
    rw [coeffField, dite_eq_left η.property]
  simp only [rigidPull, matTranspose, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one, fluxCorrectedField_apply, hcut, hcoeff]
  congr 1
  · rw [coefficientCutoff_translateCutoffSample, translateReg]
    exact congrArg (⇑(coefficientCutoff M.nu L η))
      (show matVecMul 1 (x + z) = x + z from Matrix.one_mulVec _)
  · ext a b
    rw [fluxIncrementAverage_eq_cutoffAverage, base_cube_translateSet]
    exact Ch01.volumeAverage_translateSet_eq_comp_addRight _ _ _

/-- The centered-cutoff error at any translated cube equals the ABK26
literal flux-corrected error of the translated sample. -/
theorem homogErrorS_cutoff_sub_average_eq [NeZero d] (M : ABKModel d) (L i : ℤ)
    (z : Vec d) (η : CutoffSample d) (s : ℝ) :
    homogErrorS s 1 z i (fun x ↦ coeffField M.nu L η.1 x -
      volumeAverageMat (cube z i) (fun y ↦ cutoffSum L η.1 y - cutoffSum i η.1 y)) (sigmaBar M i) =
      fluxCorrectedError M L i s (translateCutoffSample z η) := by
  rw [homogErrorS, fluxCorrectedError_characterization]
  refine homogError_eq (F := fluxCorrectedCoeffFamily M L i (originCube d i)
    (translateCutoffSample z η)) ?_ s .infinity (.finite 2) (sigmaBar M i)
  unfold IsFamilyOn
  rw [fluxCorrectedCoeffFamily,
    Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField_coeffOn_toCoeffField,
    fluxCorrectedRegField_toFun, rigidPull_cutoff_sub_average_eq]

/-- The ABK26 good-event estimate on the localized event with the
remaining upper-shell contribution within its allotted threshold. -/
theorem ae_baseLocalGood_cutoff_error_le [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, M.gamma ≤ C⁻¹ * Disorder.cstar M ^ (10 : ℕ) →
      M.gamma ≤ 1 / 256 →
      ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      M.gamma * |Real.log M.gamma| ^ (2 : ℕ) ≤
        (1 / 32 : ℝ) ^ (3 / 2 : ℝ) * Disorder.cstar M ^ (2 : ℕ) * δ →
      ∀ (l i : ℤ), i ≤ l → ∀ z : Vec d,
      ∀ᵐ η ∂(cutoffSampleLaw M).toMeasure,
        η ∈ baseLocalGood M l δ i z →
        (∑' k : {k : ℤ // l < k}, ENNReal.ofReal ((3 : ℝ) ^ ((2 - M.gamma) * (i : ℝ)) *
          shellW1InfGradNorm i ((translateCutoffSample z η).1 k.1))) ≤
          ENNReal.ofReal (baseThreshold (Disorder.cstar M) M.gamma δ / 2) →
        ∀ L : ℤ, i ≤ L →
          homogErrorS (1 / 32) 1 z i (fun x ↦ coeffField M.nu L η.1 x -
            volumeAverageMat (cube z i) (fun y ↦ cutoffSum L η.1 y - cutoffSum i η.1 y))
            (sigmaBar M i) ≤ C * δ := by
  obtain ⟨C, hC, hbound⟩ :=
    Algsuperdiff.Section4.Provider.ExcessDecay.ae_errorRepresentative_le_of_mem_goodEventAt d
  refine ⟨C, hC, ?_⟩
  intro M hγ hsmall δ hδ hlog l i hil z
  let s : {s : ℝ // 0 < s} := ⟨1 / 32, by norm_num⟩
  have hs : (s : ℝ) ∈ Set.Icc (8 * M.gamma) (1 / 4 : ℝ) := by
    change 8 * M.gamma ≤ 1 / 32 ∧ (1 / 32 : ℝ) ≤ 1 / 4
    exact ⟨by linarith only [hsmall], by norm_num⟩
  have ht := Algsuperdiff.Section4.Provider.GoodEvents.measurePreserving_translateCutoffSample M z
  filter_upwards [hbound M hγ s hs δ hδ hlog i z,
    ht.quasiMeasurePreserving.ae (ae_forall_fluxCorrectedError_eq_representative M i s)]
    with η hη heq
  intro hloc htail L hL
  have hgood := mem_goodEventBase_of_baseLocalGood M hil hδ.1.le hloc htail
  rw [homogErrorS_cutoff_sub_average_eq, heq ⟨L, hL⟩]
  exact hη hgood L hL

end AnomalousScaling.Weighted
