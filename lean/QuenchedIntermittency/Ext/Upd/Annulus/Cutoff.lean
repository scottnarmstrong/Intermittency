module

public import QuenchedIntermittency.Frozen.Defs.boundedCellError
public import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.HomogModel.Observables
import AnomalousScaling.Prelim.Pullback.Environment

/-! # Cutoff law for the bounded-shell cell error

ABK26's measurable `(2,2)` observable represents the cell, `sections/10-bounded.tex:29`, after
translating the sample to the cell centre.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support AnomalousScaling

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The literal bounded-shell error equals ABK26's representative under the cutoff law. -/
theorem boundedCellError_ae_cutoffObservable (M : ABKModel d) (z : Vec d) (n : ℤ) :
    (fun ω : Cutoff.CutoffSample d ↦ boundedCellError M z n ω.val) =ᵐ[
      (Cutoff.cutoffSampleLaw M).toMeasure]
    fun ω ↦ annularErrorObservable M n ⟨1 / 32, by norm_num⟩ (Cutoff.translateCutoffSample z ω) := by
  let := neZero_of_model M
  have h₁ : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hraw := cutoffHomogenizationErrorRaw22_ae_eq_representative22 M (n - 2) n
    (show (0 : ℝ) < 1 / 32 by norm_num) (Annealed.sigmaBar M (n - 2))
  have htranslate := Algsuperdiff.Section4.Provider.GoodEvents.measurePreserving_translateCutoffSample M z
  filter_upwards [htranslate.quasiMeasurePreserving.ae hraw] with ω hω
  have henv : envPull 1 z ω.val = (Cutoff.translateCutoffSample z ω).val := by
    funext k
    refine ShellField.ext fun x ↦ ?_
    have hmul : matVecMul (1 : Mat d) (x + z) = x + z := Matrix.one_mulVec _
    simp only [envPull, shellPull_apply, rigidPull, matTranspose, Matrix.transpose_one, hmul,
      Matrix.one_mul, Matrix.mul_one, Cutoff.translateCutoffSample_val,
      ShellField.translateSequence_apply, ShellField.translate_apply]
  have hframe :
      (Cutoff.coefficientCutoff M.nu (n - 2) (Cutoff.translateCutoffSample z ω)).toFun =
        rigidPull 1 z (coeffField M.nu (n - 2) ω.val).toFun := by
    rw [rigidPull_coeffField h₁, henv, coeffField, dite_eq_left (Cutoff.translateCutoffSample z ω).2]
  unfold boundedCellError
  rw [homogError_eq (Prelim.cutoffFamilyOn_homogFrame M n (n - 2) _ hframe)]
  exact (cutoffHomogenizationErrorRaw22_characterization M (n - 2) n
    (1 / 32) (Annealed.sigmaBar M (n - 2)) _).symm.trans hω

end QuenchedIntermittency
