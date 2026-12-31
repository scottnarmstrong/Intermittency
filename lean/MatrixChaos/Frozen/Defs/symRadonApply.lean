module

public import MatrixChaos.Frozen.Defs.matrixIntegral
public import Mathlib.Probability.BrownianMotion.Basic

/-! # `symRadonApply`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:399`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `𝓜(A) = ∫_A Π dν` for the measure `𝓜(dx) = Π(x) ν(dx)`. -/
noncomputable def symRadonApply (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  matrixIntegral (ν.restrict A) dens

end MatrixChaos
