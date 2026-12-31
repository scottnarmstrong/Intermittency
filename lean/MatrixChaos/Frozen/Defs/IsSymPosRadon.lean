module

public import Mathlib.Probability.BrownianMotion.Basic

/-! # `IsSymPosRadon`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:399`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- A Radon measure `𝓜` on `ℝ^d` with values in `Sym₊(d)`, given by its trace `ν = tr 𝓜`
(locally finite) and its density `Π` with respect to `ν` (measurable, nonnegative, of trace
one): `𝓜(dx) = Π(x) ν(dx)`. -/
structure IsSymPosRadon (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- `ν` is locally finite. -/
  locallyFinite : IsLocallyFiniteMeasure ν
  /-- The density is measurable. -/
  measurable : Measurable dens
  /-- The density is nonnegative. -/
  posSemidef : ∀ x, (dens x).PosSemidef
  /-- The density has trace one, so `ν` is the trace of `𝓜`. -/
  trace_eq_one : ∀ x, (dens x).trace = 1

end MatrixChaos
