module

public import MatrixChaos.Frozen.Defs.noiseConst
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `noiseCov`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:416-426`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- The covariance of `(c_{γ,k₀}/d)^{1/2} (𝐖_∞(f_a))_a` given `𝓕_∞` (e.noise.cov): the entry at
`((a, i, j), (b, k, l))` is `(c_{γ,k₀}/d) δ_ik ∫ f_a f_b d(𝓜_∞)_jl`, for `𝓜_∞(dx) = Π(x) ν(dx)`. -/
noncomputable def noiseCov (d : ℕ) (γ : ℝ) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin m × Fin d × Fin d) (Fin m × Fin d × Fin d) ℝ :=
  Matrix.of fun p q => noiseConst d γ k₀ / d *
    if p.2.1 = q.2.1 then ∫ x, f p.1 x * f q.1 x * dens x p.2.2 q.2.2 ∂ν else 0

end MatrixChaos
