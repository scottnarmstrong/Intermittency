module

import LagrangianIntermittency.Provider.lagStructureFn_two_near_two
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn

/-! # `lagStructureFn_two_near_two`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:163-168`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

/-- Theorem 3.5 (`01-statements.tex:163–168`), `e.C`: for every `ε > 0` there are `N₀` and `γ_ε` (depending on
`d`, `c*`, `ε`) such that for `γ ≤ γ_ε`, every `ν`, every `n`, every `m ≥ n + N₀` (and `m ≥ n + 2`, Definition
2.5) and every unit `ξ`, `|S^L_2(m,n;ξ)/(τ_n σ̄_m) − 2| ≤ ε` (with `S^L_2(m,n;ξ) < ∞`). -/
theorem lagStructureFn_two_near_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∃ γε : ℝ, 0 < γε ∧ γε ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γε →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → n + N₀ ≤ m → ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      lagStructureFn M hd hγ 2 m n ξ < ⊤ ∧
      |(lagStructureFn M hd hγ 2 m n ξ).toReal / (diffusiveTime M n * sigmaBar M m) - 2| ≤ ε :=
  by exact LagrangianIntermittency.Provider.lagStructureFn_two_near_two d hd cstar hcstar

end

end LagrangianIntermittency
