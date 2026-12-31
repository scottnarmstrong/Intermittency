module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn
public import LagrangianIntermittency.Frozen.Defs.heightError
import LagrangianIntermittency.Similarity.ESS.Cells

/-! Proof of `LagrangianIntermittency.log_structureFn_ess` (Corollary 3.7, `01-statements.tex:184–192`): the
proof is `LagrangianIntermittency.ESS.ess_cells` (`Similarity/ESS/Cells.lean`), which is also used for the
ratio. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem log_structureFn_ess (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hflat : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hflat ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hflat * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ (m : ℤ) (hm : n + 2 ≤ m),
      let H := height M.nu γ cstar m n
      let X : ℝ → ℝ := fun q ↦ Real.log ((structureFn M e' q m n hm).toReal /
        (structureFn M e' q (n + 2) n le_rfl).toReal)
      0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
      |X p - growthExponent d p * X 2| ≤
          C * growthExponent d p * Real.sqrt γ +
            C * (1 + R) / blockLength κ γ * growthExponent d p * |X 2| ∧
      |X p - p / 2 * X 2 - (growthExponent d p - p / 2) * H| ≤
          C * p * Real.sqrt γ + C * (1 + R) / blockLength κ γ * growthExponent d p * H ∧
      |Real.log (structureFn M e' p m n hm).toReal - growthExponent d p * H| ≤
          C * p * Real.sqrt γ + C * growthExponent d p / blockLength κ γ * heightError R H :=
  LagrangianIntermittency.ESS.ess_cells d hd cstar hcstar κ hκ

end

end LagrangianIntermittency.Provider
