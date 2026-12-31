module

import LagrangianIntermittency.Provider.lagMaxStructureFn_quenched_limsup
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import LagrangianIntermittency.Frozen.Defs.quenchedLagMaxStructureFn
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # `lagMaxStructureFn_quenched_limsup`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:148-151`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

/-- Corollary 3.3(c) (`01-statements.tex:148–151`), `e.A.quenched`: for every unit `ξ`, almost surely,
simultaneously for every `p ∈ [2, p♯]` and every `n` with `ϱ_{n+2} ≤ R`,
`limsup_{m→∞} (m − n)⁻¹ log₃(3^{−np} ⨍_{□_{m−2}} 𝔼^x_ω[(𝖬*_{τ_n})^p] dx) ≤ γ A_d(p)(1 + C/h)` (in `EReal`,
`log 0 = −∞`). -/
theorem lagMaxStructureFn_quenched_limsup (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ᵐ ω ∂M.P.toMeasure,
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
        Filter.limsup (fun m : ℤ ↦
            ENNReal.log (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) *
                quenchedLagMaxStructureFn M hd hγ p m n ξ ω) *
              ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop ≤
          ((γ * growthExponent d p * (1 + C / blockLength κ γ) : ℝ) : EReal) :=
  by exact LagrangianIntermittency.Provider.lagMaxStructureFn_quenched_limsup d hd cstar hcstar κ hκ

end

end LagrangianIntermittency
