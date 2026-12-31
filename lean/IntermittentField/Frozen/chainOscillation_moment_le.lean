module

import IntermittentField.Provider.chainOscillation_moment_le
public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.height

/-! # `chainOscillation_moment_le`

Source: *The intermittent field*, `sections/01-statements.tex:574-580`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Proposition 4.6, second bound of `e.dissipation.fixed`: moments of the oscillation
`M_{n+3}`. -/
theorem chainOscillation_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∀ q : ℝ, 1 ≤ q → ∃ γq : ℝ, 0 < γq ∧ ∀ T : ℝ, ∃ CqT : ℝ,
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γq → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
    ∀ n m : ℤ, n + 6 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      height M.nu γ cstar m n ≤ T →
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          chainOscillation M m e n y (n + 3) ω ^ q) ∂M.P.toMeasure ≤ ENNReal.ofReal CqT :=
  by exact IntermittentField.Provider.chainOscillation_moment_le d hd cstar hcstar κ hκ

end

end IntermittentField
