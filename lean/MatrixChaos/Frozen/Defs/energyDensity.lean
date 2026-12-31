module

public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.Probability.Martingale.Basic

/-! # `energyDensity`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:390`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The energy density `𝓟_t(x) := e^{-c(𝖢) β² t} E_t(x)ᵗ E_t(x)` (e.energy), for a version
`E'` of `E`. -/
noncomputable def energyDensity {Ω : Type*} (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((E' t ω x)ᵀ * E' t ω x)

end MatrixChaos
