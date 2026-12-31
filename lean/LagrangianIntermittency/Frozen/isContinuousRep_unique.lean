module

import LagrangianIntermittency.Provider.isContinuousRep_unique
public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep

/-! # `isContinuousRep_unique`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:37`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Uniqueness of the continuous representative (deterministic: two continuous functions equal
a.e. on the open set `U` agree on `U`). -/
theorem isContinuousRep_unique [NeZero d] {U : Set (Vec d)}
    {hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty} {a : CoeffField d}
    {ha : IsUniformlyElliptic U a} {ξ : Vec d} {u v : Vec d → ℝ}
    (hu : IsContinuousRep U hU a ha ξ u) (hv : IsContinuousRep U hU a ha ξ v) : u = v :=
  by exact LagrangianIntermittency.Provider.isContinuousRep_unique hu hv

end

end LagrangianIntermittency
