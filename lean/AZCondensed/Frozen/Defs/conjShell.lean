module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.Assumptions.ShellField.Actions
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `conjShell` (Assumption 2.1 and Assumption 2.2) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The conjugation `j ↦ (x ↦ Sᵀ j(Sx) S)` of a `C²` shell field, acting on the stored
derivatives by the chain rule (ABK's `rotateAmbient`, for an arbitrary matrix `S`). With
`S = Rᵀ` it is the paper's `x ↦ R j(Rᵀx) Rᵀ`. -/
def conjShell (S : Mat d) (j : ShellField d) : ShellField d :=
  ⟨ShellField.rotateAmbient S j.1, by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x i k ↦ ?_⟩
    · exact (ShellField.conjugateContinuousLinearMap S).hasFDerivAt.comp x
        ((j.hasFDerivAt (ShellField.matVecContinuousLinearMap S x)).comp x
          (ShellField.matVecContinuousLinearMap S).hasFDerivAt)
    · exact (ShellField.rotateDerivativeMap S).hasFDerivAt.comp x
        ((j.deriv_hasFDerivAt (ShellField.matVecContinuousLinearMap S x)).comp x
          (ShellField.matVecContinuousLinearMap S).hasFDerivAt)
    · have hskew := j.skew (ShellField.matVecContinuousLinearMap S x)
      have h : matTranspose (matTranspose S * j (ShellField.matVecContinuousLinearMap S x) * S) =
          -(matTranspose S * j (ShellField.matVecContinuousLinearMap S x) * S) := by
        simp only [matTranspose, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc] at hskew ⊢
        rw [hskew, Matrix.neg_mul, Matrix.mul_neg]
      exact congrFun (congrFun h k) i⟩

end

end AZCondensed
