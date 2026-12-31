module

public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import Algsuperdiff.Section3.Disorder.Cstar

/-! # `IsShellModel` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- AZ Assumption 1.1 for the law `M.P` with the parameters `γ` and `c*`: ABK's (J1)–(J4)
(the fields of `M`), the parameter identities, and clause (ii) with point σ-algebras. -/
def IsShellModel (M : ABKModel d) (γ cstar : ℝ) : Prop :=
  M.gamma = γ ∧ Disorder.cstar M = cstar ∧ PointRangeDependence M

end

end AnomalousScaling
