module

public import MatrixChaos.Frozen.Defs.matrixIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.BrownianMotion.Basic

/-! # `crvMass`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:495-500`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `μ^ε(A) := c_ε⁻¹ ∫_A e^{X^ε(x)} dx` with `c_ε := d⁻¹ E[tr e^{X^ε(0)}]` (`01-statements.tex:500`). -/
noncomputable def crvMass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((d : ℝ)⁻¹ * ∫ ω', (NormedSpace.exp (X ω' 0)).trace ∂P)⁻¹ •
    matrixIntegral (volume.restrict A) fun x => NormedSpace.exp (X ω x)

end MatrixChaos
