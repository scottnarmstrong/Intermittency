module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `jacobian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:10`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- The Jacobian matrix `(Df)_ij := ∂_j f_i` (`01-statements.tex:10`) of a map `f : ℝ^d → ℝ^d` at
`x`. -/
noncomputable def jacobian (f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => fderiv ℝ f x (EuclideanSpace.single j 1) i

end MatrixChaos
