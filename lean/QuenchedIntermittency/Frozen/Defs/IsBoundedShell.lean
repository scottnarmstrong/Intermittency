module

public import AnomalousScaling.Root.Defs.Shell

/-! # `IsBoundedShell`

Source: *Quenched intermittency*, `sections/01-statements.tex:258`. -/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The bound of Theorem 3.11 (`01-statements.tex:258`) on one shell field:
`|𝐣| + |∇𝐣| + |∇²𝐣| ≤ M₀` at every point of `ℝ^d`. Matrices carry the operator norm
(`01-statements.tex:23`); the derivatives carry the induced Euclidean norms of AZ's (J2) observable
(`ShellField.matrixDerivativeNorm`, `…SecondDerivativeNorm`). -/
@[expose] def IsBoundedShell (j : ShellField d) (M0 : ℝ) : Prop :=
  ∀ x : Vec d, Book.Ch02.matrixOperatorNorm (j.val.1 x) +
    ShellField.matrixDerivativeNorm (ShellField.deriv j x) +
      ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j x) ≤ M0

end

end QuenchedIntermittency
