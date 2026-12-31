module

import IntermittentField.Provider.variance_cellAvg_le
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import Mathlib.Probability.Moments.Variance

/-! # `variance_cellAvg_le`

Source: *The intermittent field*, `sections/01-statements.tex:384-397`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.12(b) at `ν > 0`: the variance bound (`e.lln.variance`) at fixed `γ`. `ψ` bounded
(`sup |ψ| ≤ Sψ`) and Lipschitz for the operator norm with constant `Lψ`; deterministic weights
`|w_Q| ≤ 1`. -/
theorem variance_cellAvg_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ R T : ℝ, ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      height M.nu γ cstar m n ≤ T →
    ∀ w : (Fin d → ℤ) → ℝ, (∀ y, |w y| ≤ 1) →
    ∀ (ψ : Mat d → ℝ) (Sψ Lψ : ℝ), (∀ A, |ψ A| ≤ Sψ) →
      (∀ A B, |ψ A - ψ B| ≤ Lψ * Book.Ch02.matrixOperatorNorm (A - B)) →
      haveI := neZero_of_model M
      variance (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
          w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) M.P.toMeasure ≤
        C * (Sψ ^ 2 + Lψ ^ 2) * γ :=
  by exact IntermittentField.Provider.variance_cellAvg_le d hd cstar hcstar

end

end IntermittentField
