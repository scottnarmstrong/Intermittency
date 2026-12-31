module

public import LagrangianIntermittency.Frozen.Defs.pathIncrement

/-! # `pathMaxIncrement`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:78-92`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `𝖬*_t = sup_{0 ≤ s ≤ t} |𝖬_s|` (`01-statements.tex:83`), in `ℝ≥0∞`. -/
@[expose] def pathMaxIncrement (U : Set (Vec d)) (u : Vec d → ℝ) (t : ℝ≥0)
    (w : ContinuousPath (Vec d)) : ℝ≥0∞ :=
  ⨆ s ∈ Set.Icc (0 : ℝ≥0) t, ENNReal.ofReal |pathIncrement U u s w|

end

end LagrangianIntermittency
