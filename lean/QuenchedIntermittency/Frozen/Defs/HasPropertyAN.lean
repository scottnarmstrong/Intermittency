module

public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
public import QuenchedIntermittency.Frozen.Defs.topShellSum

/-! # `HasPropertyAN`

Source: *Quenched intermittency*, `sections/01-statements.tex:169-174`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The property (AN) of the law `M.P` (Definition 3.5, `01-statements.tex:169–174`): for every integer `L ≥ 1` and
every real-analytic `f : 𝓑 → ℝ` with `f(0) ≠ 0`, `ℙ[f(𝐊_L) = 0] = 0`. -/
@[expose] def HasPropertyAN (M : ABKModel d) : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∀ f : SkewC2 d → ℝ, IsRealAnalytic f → f 0 ≠ 0 →
    M.P.toMeasure {ω | f (topShellSum L ω) = 0} = 0

end

end QuenchedIntermittency
