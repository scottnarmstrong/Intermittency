module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `IsIsotropicField`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:61`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random vector field `ψ` on `ℝ^d` is isotropic if `R ψ(Rᵗ ·)` has the law of `ψ` for every
`R ∈ O(d)` (`01-statements.tex:61`). -/
def IsIsotropicField (P : Measure Ω) (ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ) : Prop :=
  ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
    IdentDistrib (fun ω x => R *ᵥ ψ ω (Matrix.toEuclideanLin Rᵀ x)) ψ P P

end MatrixChaos
