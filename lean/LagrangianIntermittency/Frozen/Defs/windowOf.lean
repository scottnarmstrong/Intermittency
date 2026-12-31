module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # `windowOf`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:362-364`. -/

public section

open Filter
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `(f(sτ))_{a ≤ s ≤ b}` as an element of `C([a,b]; E)` (`01-statements.tex:362–364`): the process `f` of the
physical time seen on the window `[a,b]` of the rescaled time `s = t/τ`; `0` if it is not continuous there (a
junk value, dead wherever it is used, see the module docstring). -/
@[expose] def windowOf {E : Type*} [TopologicalSpace E] [Zero E] (a b τ : ℝ) (f : ℝ≥0 → E) :
    C(Set.Icc a b, E) :=
  by classical exact
    if h : Continuous (fun s : Set.Icc a b ↦ f ((s : ℝ) * τ).toNNReal) then ⟨_, h⟩ else 0

end

end LagrangianIntermittency
