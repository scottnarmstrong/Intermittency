module

public import SpontaneousStochasticity.Frozen.Defs.HasPathGeneratorValue
public import LagrangianIntermittency.Frozen.Defs.inviscidDiffusion

/-! # `inviscidResolvent`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:338, sections/01-statements.tex:345`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter TopologicalSpace
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The resolvent `(λ − L_G)^{−1} f` of the inviscid diffusion on `L²(G)` (`01-statements.tex:338`,
`01-statements.tex:345`): the unique `u ∈ D(L_G)` with `L_G u = λu − f`, for `L_G` SS's killed `L²(G)` generator of
`inviscidDiffusion hd hγ ω`; `0` if there is no unique such `u`. -/
@[expose] def inviscidResolvent (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ω : ℤ → ShellField d) (G : Opens (Vec d)) (lam : ℝ)
    (f : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))) :
    Lp ℝ 2 (volume.restrict (G : Set (Vec d))) :=
  by classical exact
    if h : ∃! u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
        HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u (lam • u - f)
    then Classical.choose h else 0

end

end LagrangianIntermittency
