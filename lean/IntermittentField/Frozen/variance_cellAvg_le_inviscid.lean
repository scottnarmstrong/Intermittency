module

import IntermittentField.Provider.variance_cellAvg_le_inviscid
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import Mathlib.Probability.Moments.Variance
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `variance_cellAvg_le_inviscid`

Source: *The intermittent field*, `sections/01-statements.tex:384-397`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.12(b) at `ν = 0`: the variance bound (`e.lln.variance`) at fixed `γ`. `ψ` bounded
(`sup |ψ| ≤ Sψ`) and Lipschitz for the operator norm with constant `Lψ`; deterministic weights
`|w_Q| ≤ 1`. At `ν = 0`, `ϱ_{n+2} = 0`, so `R` drops out (`∀ R` is vacuous); `H_m(n)` is the
`ν = 0` height. -/
theorem variance_cellAvg_le_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ T : ℝ, ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → height 0 γ cstar m n ≤ T →
    ∀ w : (Fin d → ℤ) → ℝ, (∀ y, |w y| ≤ 1) →
    ∀ (ψ : Mat d → ℝ) (Sψ Lψ : ℝ), (∀ A, |ψ A| ≤ Sψ) →
      (∀ A B, |ψ A - ψ B| ≤ Lψ * Book.Ch02.matrixOperatorNorm (A - B)) →
      variance (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
          w y * ψ (inviscidCellMatrix m (latticePt n y) n ω)) M.P.toMeasure ≤
        C * (Sψ ^ 2 + Lψ ^ 2) * γ :=
  by exact IntermittentField.Provider.variance_cellAvg_le_inviscid d hd cstar hcstar

end

end IntermittentField
