module

import LagrangianIntermittency.Provider.inviscidResolvent_eq
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent

/-! # `inviscidResolvent_eq`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:338, sections/01-statements.tex:345`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter TopologicalSpace
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Characterization of `inviscidResolvent`: when `L_G u = λu − f` has a unique solution, it is
`inviscidResolvent`. -/
theorem inviscidResolvent_eq (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ω : ℤ → ShellField d) (G : Opens (Vec d)) (lam : ℝ)
    (f : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (h : ∃! u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
      HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u (lam • u - f))
    {u : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))}
    (hu : HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u (lam • u - f)) :
    inviscidResolvent hd hγ ω G lam f = u :=
  by exact LagrangianIntermittency.Provider.inviscidResolvent_eq hd hγ ω G lam f h hu

end

end LagrangianIntermittency
