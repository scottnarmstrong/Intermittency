module

public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import Mathlib.Probability.BrownianMotion.Basic

/-! # `energyM`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:390`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `∫ f d𝓜_t = ∫ f(x) 𝓟_t(x) dx` (e.energy); `𝓜_t(A)` is the case `f = 1_A`. -/
noncomputable def energyM {Ω : Type*} (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  matrixIntegral volume (fun x => f x • energyDensity σS2 σΩ2 β E' t ω x)

end MatrixChaos
