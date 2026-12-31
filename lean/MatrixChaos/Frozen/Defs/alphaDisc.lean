module

public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.mBeta
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `alphaDisc`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:441-449`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

variable (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- `α_β^disc := log_3 (E[|e^{β X_0(0)}|_F²] / (d m_β²))` (e.sep.disc). -/
noncomputable def alphaDisc (β : ℝ) : ℝ :=
  Real.logb 3 ((∫ ω, frobNorm (NormedSpace.exp (β • X 0 ω 0)) ^ 2 ∂P) / (d * mBeta P X β ^ 2))

end MatrixChaos
