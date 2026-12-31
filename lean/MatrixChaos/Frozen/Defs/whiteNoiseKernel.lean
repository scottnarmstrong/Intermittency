module

public import Mathlib.Probability.Process.Filtration

/-! # `whiteNoiseKernel`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:342`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The integrand of the white-noise realization (`01-statements.tex:342`):
`(z, s) ↦ 1_{[0, t]}(s) e^{sd/2} φ(e^s (x - z))`, so that
`X_t(x) = ∫_0^t ∫ e^{sd/2} φ(e^s(x - z)) 𝐖(dz, ds) = 𝐖(whiteNoiseKernel φ t x)`. -/
noncomputable def whiteNoiseKernel (φ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) t)
    (fun s => Real.exp (s * d / 2) * φ (Real.exp s • (x - p.1))) p.2

end MatrixChaos
