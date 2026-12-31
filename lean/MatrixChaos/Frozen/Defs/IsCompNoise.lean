module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `IsCompNoise`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:217-221`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The noise of Definition 3.2 (`01-statements.tex:216`): `(W_u(x))_{u ≥ 0, x ∈ ℝ^d}` is a centred Gaussian
field with values in `ℝ^d`, continuous in `u` and smooth in `x`, with (e.comp.noise)
`E[(W_u(x))_i (W_{u'}(y))_k] = ∫_0^{u ∧ u'} e^{-2r} Q_ik(e^r (x - y)) dr`. The values are random variables;
continuity in `u` and smoothness in `x` hold for every `ω`. -/
structure IsCompNoise (P : Measure Ω)
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- Each `W_u(x)` is a random vector. -/
  measurable : ∀ u x, Measurable fun ω => W u ω x
  /-- `W` is a Gaussian field (indexed by `(u, x)`). -/
  gaussian : IsGaussianProcess (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => W p.1 ω p.2) P
  /-- `W` is centred. -/
  centred : ∀ u x, ∫ ω, W u ω x ∂P = 0
  /-- Continuity in `u`. -/
  continuous : ∀ ω x, Continuous fun u => W u ω x
  /-- Smoothness in `x`. -/
  smooth : ∀ u ω, ContDiff ℝ (⊤ : ℕ∞) (W u ω)
  /-- The covariance (e.comp.noise). -/
  cov : ∀ u u' x y i k, ∫ ω, W u ω x i * W u' ω y k ∂P =
    ∫ r in (0 : ℝ)..(min u u' : ℝ≥0), Real.exp (-2 * r) * Q (Real.exp r • (x - y)) i k

end MatrixChaos
