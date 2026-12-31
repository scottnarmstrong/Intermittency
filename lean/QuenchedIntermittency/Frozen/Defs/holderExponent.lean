module

public import IntermittentField.Frozen.Defs.inviscidSolution
public import Mathlib.Topology.MetricSpace.Holder

/-! # `holderExponent`

Source: *Quenched intermittency*, `sections/01-statements.tex:310`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `α_H(ξ)` (`01-statements.tex:310`) on the closed central ninth. The Hölder hypothesis certifies
the set of positive admissible exponents is nonempty. The Hölder class is independent of the choice
of norm on `Vec d`. -/
@[expose] def holderExponent [NeZero d] (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1)
    (ω : ℤ → ShellField d)
    (_hH : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ C : ℝ≥0,
      HolderOnWith C α.toNNReal (inviscidSolution 0 ξ ω) (closure (cube 0 (-2)))) : ℝ :=
  sSup {α : ℝ | 0 < α ∧ α ≤ 1 ∧ ∃ C : ℝ≥0,
    HolderOnWith C α.toNNReal (inviscidSolution 0 ξ ω) (closure (cube 0 (-2)))}

end

end QuenchedIntermittency
