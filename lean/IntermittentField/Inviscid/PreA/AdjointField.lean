module

public import IntermittentField.Inviscid.PreA.LocalizedError
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Prelim.Compare.Flux

/-! # The adjoint coefficient field is the cutoff at the negated shells -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- For a good shell sequence the adjoint of `a_0` is the coefficient cutoff at the negated
shells, pointwise. -/
theorem ivpre_adjointField (ν : ℝ) (ω : ℤ → ShellField d) (h : Cutoff.LowerTailGood ω)
    (x : Vec d) :
    adjointCoeffField (coeffField ν 0 ω).toFun x =
      (Cutoff.coefficientCutoff ν 0 (Cutoff.negateCutoffSample ⟨ω, h⟩)).toCoeffField x := by
  unfold coeffField
  rw [dite_eq_left h]
  have hs := Cutoff.cutoff_skew 0 (⟨ω, h⟩ : Cutoff.CutoffSample d) x
  have hn : (Cutoff.coefficientCutoff ν 0 (Cutoff.negateCutoffSample ⟨ω, h⟩)).toCoeffField x =
      ν • (1 : Mat d) + -(Cutoff.cutoff 0 ⟨ω, h⟩ x) := by
    change ν • (1 : Mat d) + Cutoff.cutoff 0 (Cutoff.negateCutoffSample ⟨ω, h⟩) x = _
    rw [Cutoff.cutoff_negateCutoffSample]
    exact congrArg (ν • (1 : Mat d) + ·) (Algsuperdiff.Probability.negReg_apply _ x)
  rw [hn]
  change (ν • (1 : Mat d) + Cutoff.cutoff 0 ⟨ω, h⟩ x).transpose = _
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hs]

/-- For a good shell sequence the adjoint of `a_0` is `ν I - k_0`. -/
theorem ivpre_adjointField_eq (ν : ℝ) (ω : ℤ → ShellField d) (h : Cutoff.LowerTailGood ω)
    (x : Vec d) : adjointCoeffField (coeffField ν 0 ω).toFun x =
      ν • (1 : Mat d) + (-1 : ℝ) • Cutoff.cutoff 0 ⟨ω, h⟩ x := by
  rw [ivpre_adjointField ν ω h x]
  change ν • (1 : Mat d) + Cutoff.cutoff 0 (Cutoff.negateCutoffSample ⟨ω, h⟩) x = _
  rw [Cutoff.cutoff_negateCutoffSample, Algsuperdiff.Probability.negReg_apply, neg_one_smul]

end IntermittentField
