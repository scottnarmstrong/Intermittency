module

import LagrangianIntermittency.Provider.lagStructureFn_molecular
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg

/-! # `lagStructureFn_molecular`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:126-134`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

/-- Corollary 3.2 (`01-statements.tex:126–134`): the molecular regime `ϱ_{n+2} ≤ C_mol/h` (`e.A.mol` and the
same bounds for `D^L_p` with `(Cp)^p`), and the exponents in time (`e.A.time`): along every sequence of such
`(ν, n, m)` at a fixed law with `m − n → ∞`, for fixed `p`,
`limsup |log(3^{−mp} S^L_p(m,n)) / log(τ_n/τ_m) − ϑ_p| ≤ C γ A_d(p)/h`, `ϑ_p = (p − γA_d(p))/(2 − γ)`
(`ε`-form). -/
theorem lagStructureFn_molecular (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (Cmol : ℝ)
    (hCmol : 0 ≤ Cmol) :
    ∃ csharp c C γ₁ : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧
      γ₁ ≤ 1 / 32 ∧
    (∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let G : ℝ → ℝ := fun σ ↦
          (3 : ℝ) ^ (γ * growthExponent d p * (m - n) * (1 + σ * C / blockLength κ γ))
        let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
        ENNReal.ofReal (c ^ p * G (-1)) ≤ s * lagStructureFnAvg M hd hγ p m n ∧
          lagStructureFnAvg M hd hγ p m n ≤ lagMaxStructureFnAvg M hd hγ p m n ∧
          s * lagMaxStructureFnAvg M hd hγ p m n ≤ ENNReal.ofReal ((C * Real.sqrt p) ^ p * G 1) ∧
          ENNReal.ofReal (c ^ p * G (-1)) ≤ s * lagDissipationFnAvg M hd hγ p m n ∧
          s * lagDissipationFnAvg M hd hγ p m n ≤ ENNReal.ofReal ((C * p) ^ p * G 1)) ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) → (∀ N, IsRotationInvariant (M N)) →
    (∀ N, (M N).P = (M 0).P) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ Cmol / blockLength κ γ) →
    Tendsto (fun N ↦ m N - n N) atTop atTop →
      let ϑ : ℝ := (p - γ * growthExponent d p) / (2 - γ)
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        |Real.log ((3 : ℝ) ^ (-(m N : ℝ) * p) * (lagStructureFnAvg (M N) hd hγ p (m N) (n N)).toReal) /
            Real.log (diffusiveTime (M N) (n N) / diffusiveTime (M N) (m N)) - ϑ| ≤
          C * γ * growthExponent d p / blockLength κ γ + ε :=
  by exact LagrangianIntermittency.Provider.lagStructureFn_molecular d hd cstar hcstar κ hκ Cmol hCmol

end

end LagrangianIntermittency
