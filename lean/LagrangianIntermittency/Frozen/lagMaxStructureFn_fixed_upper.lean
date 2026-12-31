module

import LagrangianIntermittency.Provider.lagMaxStructureFn_fixed_upper
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn

/-! # `lagMaxStructureFn_fixed_upper`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:144`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

/-- Corollary 3.3(a) (`01-statements.tex:144`): fixed slopes, upper bounds. For every unit `ξ`,
`m ≥ n + 2` with `ϱ_{n+2} ≤ R` and `p ∈ [2, p♯]`,
`3^{−np} S^{L,*}_p(m,n;ξ) ≤ (C√p)^p e^{A_d(p)H + E_p}` and
`3^{−np} D^L_p(m,n;ξ) ≤ (Cp)^p e^{A_d(p)H + E_p}`. -/
theorem lagMaxStructureFn_fixed_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      s * lagMaxStructureFn M hd hγ p m n ξ ≤
          ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H + Ep)) ∧
        s * lagDissipationFn M hd hγ p m n ξ ≤
          ENNReal.ofReal ((C * p) ^ p * Real.exp (growthExponent d p * H + Ep)) :=
  by exact LagrangianIntermittency.Provider.lagMaxStructureFn_fixed_upper d hd cstar hcstar κ hκ

end

end LagrangianIntermittency
