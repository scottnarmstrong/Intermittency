module

import IntermittentField.Provider.structureFn_almost_monotone
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn

/-! # `structureFn_almost_monotone`

Source: *The intermittent field*, `sections/01-statements.tex:471-487`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Proposition 4.1(1): positivity, finiteness and almost monotonicity of `𝒮_p(·;n)`. -/
theorem structureFn_almost_monotone (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hstar : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      (∀ (s : ℤ) (hs : n + 2 ≤ s), 0 < structureFn M e' p s n hs ∧ structureFn M e' p s n hs < ⊤) ∧
      (∀ (s s' : ℤ) (hs' : n + 2 ≤ s') (hss' : s' ≤ s),
        blockLength κ γ ∣ s - s' ∨ s' = n + 2 →
        structureFn M e' p s' n hs' ≤
          ENNReal.ofReal (Real.exp (C * p * Real.sqrt γ)) * structureFn M e' p s n (hs'.trans hss')) ∧
      Real.exp (C * p * Real.sqrt γ) < 2 :=
  by exact IntermittentField.Provider.structureFn_almost_monotone d hd cstar hcstar κ hκ

end

end IntermittentField
