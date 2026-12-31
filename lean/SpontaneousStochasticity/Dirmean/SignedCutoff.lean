module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Fixed.FieldScalars
import SpontaneousStochasticity.Blocks.FieldSymmetry

/-! # The two orientations of the retained cutoff -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Interfaces.Fixed
open Algsuperdiff.Section3.Cutoff (shellIndexSigma shellIndexSigma_le_borel)

/-- The retained cutoff in either orientation has the same reference
diffusivity, and its coefficient is jointly measurable. -/
theorem dirichlet_signed_cutoff {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (adjoint : Bool) :
    let κ := fun ω x => (if adjoint then (-1 : ℝ) else 1) • Blocks.retainedShellSum m ∅ ∅ ω x
    let A := fun ω x => Interfaces.Compare.comparisonOrient adjoint ((ν : ℝ) • (1 : Mat d) +
      Blocks.retainedShellSum m ∅ ∅ ω x)
    let G := ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel (d := d) (Set.Iic m)⟩
    isFixedCutoffField γ m m κ G ∧
    (∀ ω x, A ω x = (ν : ℝ) • (1 : Mat d) + κ ω x) ∧
    Measurable (Function.uncurry A) ∧
    ∃ hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ m),
      Grad.shellEffectiveConductivity (Grad.shellSkewCoeffLaw P ν hκ) = effectiveDiffusivity P hP m ν := by
  intro κ A G
  refine ⟨⟨adjoint, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_, ?_, ?_⟩
  · intro ω x
    cases adjoint
    · change _ = _ + 1 • _
      rw [one_smul]
      rfl
    · change ((ν : ℝ) • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x).transpose =
        (ν : ℝ) • (1 : Mat d) + (-1 : ℝ) • Blocks.retainedShellSum m ∅ ∅ ω x
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
        Blocks.retainedShellSum_skew m ∅ ∅ ω x, neg_one_smul]
  · have hm : Measurable (Blocks.retainedShellSum (d := d) m ∅ ∅) :=
      (Blocks.measurable_retainedShellSum m ∅ ∅).mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
    have hc : Continuous (Interfaces.Compare.comparisonOrient adjoint : Mat d → Mat d) := by
      cases adjoint
      · exact continuous_id
      · exact continuous_id.matrix_transpose
    exact hc.measurable.comp (measurable_const.add
      (continuous_eval.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)))
  · let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    cases adjoint
    · have hκ' : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ m) := by
        simpa only [κ, Bool.false_eq_true, ite_false, one_smul] using hκ
      refine ⟨hκ', ?_⟩
      simpa only [κ, Bool.false_eq_true, ite_false, one_smul] using
        (Fixed.fixed_cutoff_reference_eq hP m ν).1
    · have hκ' : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ m) := by
        simpa only [κ, ite_true, neg_one_smul] using Grad.stationarySkewField_neg hκ
      refine ⟨hκ', ?_⟩
      simpa only [κ, ite_true, neg_one_smul] using (Fixed.fixed_cutoff_reference_eq hP m ν).2

end SpontaneousStochasticity.Dirmean
