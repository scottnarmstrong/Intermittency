module

import AnomalousScaling.Provider.first_scales
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.tau

/-! # `first_scales` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

/-- AZ Proposition 3.9 (the first scales). -/
theorem first_scales (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
      0 < structureFunction M n e e' p (n + 2 + g) ∧ structureFunction M n e e' p (n + 2 + g) < ⊤ ∧
      |Real.log ((structureFunction M n e e' p (n + 2 + g)).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        growthExponent d p * tau M.nu γ cstar (n + 2) g| ≤ C * p * Real.sqrt γ :=
  by exact AnomalousScaling.Provider.first_scales d hd cstar hcstar κ hκ

end

end AnomalousScaling
