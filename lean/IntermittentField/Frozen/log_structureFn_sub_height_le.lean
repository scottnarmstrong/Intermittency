module

import IntermittentField.Provider.log_structureFn_sub_height_le
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn

/-! # `log_structureFn_sub_height_le`

Source: *The intermittent field*, `sections/01-statements.tex:471-487`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Proposition 4.1(2), `e.cross.law`, and the upper bound that follows it. -/
theorem log_structureFn_sub_height_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hstar : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ (m : ℤ) (hm : n + 2 ≤ m),
      let Λ := height M.nu γ cstar m n
      0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
      |Real.log ((structureFn M e' p m n hm).toReal / (structureFn M e' p (n + 2) n le_rfl).toReal) -
          growthExponent d p * Λ| ≤
        C * p * Real.sqrt γ + C * growthExponent d p / blockLength κ γ *
          min ((1 + R) * Λ) (Λ + 1 / 2 * Real.log (1 + R)) ∧
      structureFn M e' p m n hm ≤
        ENNReal.ofReal (Real.exp (C * p * Real.sqrt γ + 3 / 2 * growthExponent d p * Λ)) :=
  by exact IntermittentField.Provider.log_structureFn_sub_height_le d hd cstar hcstar κ hκ

end

end IntermittentField
