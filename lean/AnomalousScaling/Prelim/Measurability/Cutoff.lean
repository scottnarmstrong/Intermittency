module

public import AnomalousScaling.Frozen.Defs.coeffField

/-!
# Measurability of the cutoff field

The total coefficient field of AZ §1.2, including its constant value on the exceptional set, is
measurable for the regular coefficient field `σ`-algebra and continuous in space.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling

variable {d : ℕ}

/-- The total cutoff field is measurable for the regular coefficient field sigma algebra. -/
theorem measurable_coeffField (ν : ℝ) (m : ℤ) :
    Measurable (coeffField (d := d) ν m) := by
  apply measurable_of_restrict_of_restrict_compl (Cutoff.measurableSet_lowerTailGoodSet d)
  · change Measurable (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val)
    have heq : (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val) =
        Cutoff.coefficientCutoff ν m := by
      funext ω
      exact dite_eq_left ω.property
    rw [heq]
    exact Cutoff.measurable_coefficientCutoff ν m
  · have heq : (Cutoff.lowerTailGoodSet d)ᶜ.domRestrict (coeffField ν m) =
        fun _ ↦ RegCoeffField.constRegCoeffField (ν • (1 : Mat d)) := by
      funext ω
      exact dite_eq_right ω.property
    rw [heq]
    exact measurable_const

/-- Each cutoff field is spatially continuous. -/
theorem continuous_coeffField (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) :
    Continuous (fun x ↦ coeffField ν m ω x) := by
  classical
  refine continuous_matrix fun i j ↦ ?_
  unfold coeffField
  split_ifs with h
  · simp only [Cutoff.coefficientCutoff_apply, Matrix.add_apply]
    exact continuous_const.add (Cutoff.continuous_cutoff_entry m ⟨ω, h⟩ i j)
  · exact continuous_const

end AnomalousScaling
