module

public import LagrangianIntermittency.InviscidRes.ResolventBind.Main

/-! Proof of `LagrangianIntermittency.existsUnique_inviscidResolvent`: `lrres_existsUnique`
(`01-statements.tex:338`, `01-statements.tex:345`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter TopologicalSpace
open Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem existsUnique_inviscidResolvent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γSS : ℝ, 0 < γSS ∧ γSS ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γSS →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∀ G : Opens (Vec d), (G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
        ∃! u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
          HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u (lam • u - f) :=
  LagrangianIntermittency.InviscidRes.lrres_existsUnique d hd cstar hcstar

end

end LagrangianIntermittency.Provider
