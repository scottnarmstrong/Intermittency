module

import LagrangianIntermittency.Provider.lagStructureFn_two_comparable
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn

/-! # `lagStructureFn_two_comparable`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:111-114`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

/-- Theorem 3.1(a) (`01-statements.tex:111–114`), `e.A.two`: for `γ ≤ γ₁`, every `ν`, all `m ≥ n + 2` and
every unit `ξ`, `c τ_n σ̄_m ≤ S^L_2(m,n;ξ) = D^L_2(m,n;ξ) ≤ C τ_n σ̄_m`. (The constants depend only on `d` and
`c*`, 08:45.) -/
theorem lagStructureFn_two_comparable (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c C γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ENNReal.ofReal (c * diffusiveTime M n * sigmaBar M m) ≤ lagStructureFn M hd hγ 2 m n ξ ∧
      lagStructureFn M hd hγ 2 m n ξ = lagDissipationFn M hd hγ 2 m n ξ ∧
      lagStructureFn M hd hγ 2 m n ξ ≤ ENNReal.ofReal (C * diffusiveTime M n * sigmaBar M m) :=
  by exact LagrangianIntermittency.Provider.lagStructureFn_two_comparable d hd cstar hcstar

end

end LagrangianIntermittency
