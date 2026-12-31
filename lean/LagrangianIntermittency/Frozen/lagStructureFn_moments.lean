module

import LagrangianIntermittency.Provider.lagStructureFn_moments
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg

/-! # `lagStructureFn_moments`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:116-120`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

/-- Theorem 3.1(b) (`01-statements.tex:116–120`), `e.A.law`, `e.A.dissipation`: for `γ ≤ γ_R`, `ϱ_{n+2} ≤ R`
and `2 ≤ p ≤ p♯ = c♯ (γh)^{−1/2}`, with `H = H_m(n)` and `E_p = C h⁻¹ A_d(p) B_R(H)`,
`c^p e^{A_d(p)H − E_p} ≤ 3^{−np} S^L_p(m,n) ≤ 3^{−np} S^{L,*}_p(m,n) ≤ (C√p)^p e^{A_d(p)H + E_p}` and
`c^p e^{A_d(p)H − E_p} ≤ 3^{−np} D^L_p(m,n) ≤ (Cp)^p e^{A_d(p)H + E_p}`. -/
theorem lagStructureFn_moments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagStructureFnAvg M hd hγ p m n ∧
        lagStructureFnAvg M hd hγ p m n ≤ lagMaxStructureFnAvg M hd hγ p m n ∧
        s * lagMaxStructureFnAvg M hd hγ p m n ≤
          ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H + Ep)) ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagDissipationFnAvg M hd hγ p m n ∧
        s * lagDissipationFnAvg M hd hγ p m n ≤
          ENNReal.ofReal ((C * p) ^ p * Real.exp (growthExponent d p * H + Ep)) :=
  by exact LagrangianIntermittency.Provider.lagStructureFn_moments d hd cstar hcstar κ hκ

end

end LagrangianIntermittency
