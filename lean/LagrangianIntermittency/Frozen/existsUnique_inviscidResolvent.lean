module

import LagrangianIntermittency.Provider.existsUnique_inviscidResolvent
public import SpontaneousStochasticity.Frozen.Defs.HasPathGeneratorValue
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import LagrangianIntermittency.Frozen.Defs.inviscidDiffusion

/-! # `existsUnique_inviscidResolvent`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:338, sections/01-statements.tex:345`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter TopologicalSpace
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The resolvent `(λ − L_G)^{−1}` is defined on all of `L²(G)` (`01-statements.tex:338`, `01-statements.tex:345`):
there is `γ_SS ∈ (0, 1/32]`, depending only on `d` and `c*`, such that for `γ ≤ γ_SS` and every law of the shells
satisfying (J0)–(J4) of SS Section 1.2, almost surely, for `G = ℝ^d` and `G = □_M`, every `λ > 0` and every
`f ∈ L²(G)`, the equation `L_G u = λu − f` has exactly one solution `u ∈ D(L_G)`. -/
theorem existsUnique_inviscidResolvent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γSS : ℝ, 0 < γSS ∧ γSS ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γSS →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∀ G : Opens (Vec d), (G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
        ∃! u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
          HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u (lam • u - f) :=
  by exact LagrangianIntermittency.Provider.existsUnique_inviscidResolvent d hd cstar hcstar

end

end LagrangianIntermittency
