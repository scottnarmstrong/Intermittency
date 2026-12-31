module

public import Algsuperdiff.Assumptions.ShellField.J2Observable
public import Mathlib.MeasureTheory.Function.EssSup

/-! Essential supremum norms of matrix fields and derivative tensors. -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

/-- The essential supremum of the matrix operator norm. -/
noncomputable def matrixFieldLInf (Q : Set (Vec d)) (K : CoeffField d) : ℝ≥0∞ :=
  essSup (fun x ↦ ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (K x))) (volume.restrict Q)

/-- The essential supremum of the first derivative tensor norm. -/
noncomputable def matrixDerivativeLInf (Q : Set (Vec d))
    (D : Vec d → ShellField.MatrixDerivative d) : ℝ≥0∞ :=
  essSup (fun x ↦ ENNReal.ofReal (ShellField.matrixDerivativeNorm (D x))) (volume.restrict Q)

/-- The essential supremum of the second derivative tensor norm. -/
noncomputable def matrixSecondDerivativeLInf (Q : Set (Vec d))
    (D : Vec d → ShellField.MatrixSecondDerivative d) : ℝ≥0∞ :=
  essSup (fun x ↦ ENNReal.ofReal (ShellField.matrixSecondDerivativeNorm (D x))) (volume.restrict Q)

end AZCondensed
