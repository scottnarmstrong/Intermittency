module

import LagrangianIntermittency.Provider.chainOscillation_moment_growing_le
public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError

/-! # `chainOscillation_moment_growing_le`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:488-492`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 4.3 (`01-statements.tex:488–492`), `e.osc`: oscillation moments of growing order. `k_b` (the
integer of *The intermittent field*'s Lemma 4.5) depends only on `d`. -/
theorem chainOscillation_moment_growing_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ kb : ℕ, 4 ≤ kb ∧ ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 → ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 →
    ∃ cx γx C Hx : ℝ, 0 < cx ∧ cx ≤ 1 ∧ 0 < γx ∧ 1 ≤ C ∧ 1 ≤ Hx ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γx → Hx * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ n m : ℤ, n + kb + 6 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ j : ℤ, n + 3 ≤ j → j ≤ m - kb - 3 →
    ∀ r : ℝ, 2 ≤ r → r ≤ cx * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m (j - 2)
      (∀ y ∈ cellIndex d n (m - 2),
        AEMeasurable (fun ω ↦ chainOscillation M m ξ n y j ω) M.P.toMeasure) ∧
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          chainOscillation M m ξ n y j ω ^ r) ∂M.P.toMeasure) ^ (1 / r) ≤
        ENNReal.ofReal (C * Real.exp (growthExponent d r / r *
          (H + C / blockLength κ γ * heightError R H))) :=
  by exact LagrangianIntermittency.Provider.chainOscillation_moment_growing_le d hd

end

end LagrangianIntermittency
