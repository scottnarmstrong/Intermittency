module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import SpontaneousStochasticity.Frozen.Defs.PathLaw

/-! # `startAverage`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:78-92`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `⨍_S E^x[G] dx` for a family of path laws `L`: the starting point uniform in `S`. -/
@[expose] def startAverage (L : Vec d → PathLaw d) (S : Set (Vec d))
    (G : ContinuousPath (Vec d) → ℝ≥0∞) : ℝ≥0∞ :=
  (volume S)⁻¹ * ∫⁻ x in S, ∫⁻ w, G w ∂(L x).toMeasure

end

end LagrangianIntermittency
