module

import LagrangianIntermittency.Provider.inviscidResolvent_noSaturation
public import AnomalousScaling.Frozen.Defs.growthExponent
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import LagrangianIntermittency.Frozen.Defs.incrementExponent
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent

/-! # `inviscidResolvent_noSaturation`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:344-354`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter TopologicalSpace
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 3.17 (`01-statements.tex:344-354`, `e.H.resolvent`), with its "in particular": there are
`C_reg ≥ 1` and `γ_SS ∈ (0, 1/32]`, depending only on `d` and `c*`, with `C_reg √γ_SS + γ_SS ≤ 1/4`, such that
for `γ ≤ γ_SS` and every law of the shells satisfying (J0)–(J4) of SS Section 1.2, almost surely, for
`G = ℝ^d` and `G = □_M` (`M ≥ 1`), every `λ > 0` and every real `f ∈ L²(G) ∩ L^∞(G)`, `u = (λ − L_G)^{−1} f`:
`u` is in the domain of `L_G` with `L_G u = λu − f`, has a representative continuous in `G`, and for every
such representative, every open ball `B` with `B̄ ⊆ G`, every unit `v` and every `p > 0`:
`ζ_p(u;B,v) ≥ (1 − γ/2) p` if `p ≤ 2`, `ζ_p(u;B,v) ≥ (2 − γ) + (1 − C_reg √γ)(p − 2)` if `p ≥ 2`,
and `ζ_p(u;B,v) > p − γ A_d(p)` if `p > 2(d+2) C_reg γ^{−1/2} − d − 2`. -/
theorem inviscidResolvent_noSaturation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ Creg * Real.sqrt γSS + γSS ≤ 1 / 4 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γSS →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∀ G : Opens (Vec d), (G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
        MemLp (⇑f) ⊤ (volume.restrict (G : Set (Vec d))) →
        HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G (inviscidResolvent hd hγ ω G lam f)
          (lam • inviscidResolvent hd hγ ω G lam f - f) ∧
        (∃ w : Vec d → ℝ, ContinuousOn w G ∧
          w =ᵐ[volume.restrict (G : Set (Vec d))] ⇑(inviscidResolvent hd hγ ω G lam f)) ∧
        ∀ w : Vec d → ℝ, ContinuousOn w G →
          w =ᵐ[volume.restrict (G : Set (Vec d))] ⇑(inviscidResolvent hd hγ ω G lam f) →
        ∀ (c : Vec d) (ρ : ℝ), 0 < ρ →
          closure {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ} ⊆ (G : Set (Vec d)) →
        ∀ v : Vec d, Book.Ch02.vecNorm v = 1 → ∀ p : ℝ, 0 < p →
          (p ≤ 2 → (((1 - γ / 2) * p : ℝ) : EReal) ≤
            incrementExponent p w {x | Book.Ch02.vecNorm (x - c) < ρ} v) ∧
          (2 ≤ p → (((2 - γ) + (1 - Creg * Real.sqrt γ) * (p - 2) : ℝ) : EReal) ≤
            incrementExponent p w {x | Book.Ch02.vecNorm (x - c) < ρ} v) ∧
          (2 * (d + 2) * Creg * γ ^ (-(1 / 2 : ℝ)) - d - 2 < p →
            ((p - γ * growthExponent d p : ℝ) : EReal) <
              incrementExponent p w {x | Book.Ch02.vecNorm (x - c) < ρ} v) :=
  by exact LagrangianIntermittency.Provider.inviscidResolvent_noSaturation d hd cstar hcstar

end

end LagrangianIntermittency
