module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance

/-! # `mBeta`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:441-449`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

variable (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- `m_β := d⁻¹ E[tr e^{β X_0(0)}]` (`01-statements.tex:443`). -/
noncomputable def mBeta (β : ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∫ ω, (NormedSpace.exp (β • X 0 ω 0)).trace ∂P

end MatrixChaos
