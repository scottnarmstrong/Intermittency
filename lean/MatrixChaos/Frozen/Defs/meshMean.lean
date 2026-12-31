module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `meshMean`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:96`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `m_δ := d⁻¹ E[tr e^{β G_δ}]` with `δ := T/N` (`01-statements.tex:95`). -/
noncomputable def meshMean (P : Measure Ω) (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (β : ℝ)
    (T : ℝ≥0) (N : ℕ) : ℝ :=
  (d : ℝ)⁻¹ * ∫ ω, (NormedSpace.exp (β • G (T / N) ω)).trace ∂P

end MatrixChaos
