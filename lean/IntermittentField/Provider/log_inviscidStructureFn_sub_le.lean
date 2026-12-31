module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Conventions.Growth

/-! Proof of the theorem `IntermittentField.log_inviscidStructureFn_sub_le`
(`sections/01-statements.tex:221-270`, proof 08:31-33), from `Exponents/Conventions/Growth.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem log_inviscidStructureFn_sub_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      4 ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ (N : ℤ) (hN : 2 ≤ N),
        0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤ ∧
        |Real.log (inviscidStructureFn M e' p N hN).toReal -
            γ * growthExponent d p * (N - 2) * Real.log 3| ≤
          C * p * Real.sqrt γ + C / blockLength κ γ * γ * growthExponent d p * (N - 2) :=
  IntermittentField.exconv_log_inviscidStructureFn_sub_le d hd cstar hcstar κ hκ

end

end IntermittentField.Provider
