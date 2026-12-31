module

public import AZCondensed.Frozen.Defs.PointRangeDependence
public import Algsuperdiff.Section3.Disorder.Cstar

/-! # `IsShellModel` (Assumption 2.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- Assumption 2.1 for the law `M.P`, with the parameters `γ` and `c*`. The fields of `M` give `d ≥ 2`, `0 < γ ≤ 1/4`,
`ν = M.nu > 0` and clauses (i)–(v), with the range of dependence in (ii) for integral-generated σ-algebras;
`PointRangeDependence` is (ii) as printed, with point σ-algebras. The bounds `0 < c* ≤ 3/2` are consequences. -/
def IsShellModel (M : ABKModel d) (γ cstar : ℝ) : Prop :=
  M.gamma = γ ∧ Disorder.cstar M = cstar ∧ PointRangeDependence M

end

end AZCondensed
