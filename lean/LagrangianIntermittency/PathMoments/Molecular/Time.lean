module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime

/-! # The diffusive times under the molecular condition (`sections/09-path.tex:160`)

`log (τ_n/τ_m) = −2 (m − n) log 3 + log (σ̄_m/σ̄_n)`; with `t = γ (m − n − 2) log 3`,
`t ≥ H ≥ t − ½ log (1 + C_mol)` and `∣log (σ̄_m/σ̄_n) − H∣ ≤ 1` this gives
`∣log (τ_n/τ_m) + (2 − γ)(m − n) log 3∣ ≤ 1 + 2γ log 3 + ½ log (1 + C_mol)`. -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling IntermittentField

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

theorem ljmol_log_time (M : ABKModel d) {γ cstar Cm : ℝ} {n m : ℤ}
    (hσ : |Real.log (sigmaBar M m / sigmaBar M n) - height M.nu γ cstar m n| ≤ 1)
    (hHt : height M.nu γ cstar m n ≤ γ * ((m : ℝ) - n - 2) * Real.log 3)
    (hHl : γ * ((m : ℝ) - n - 2) * Real.log 3 - 1 / 2 * Real.log (1 + Cm) ≤
      height M.nu γ cstar m n) (hγ : 0 ≤ γ) :
    |Real.log (diffusiveTime M n / diffusiveTime M m) + (2 - γ) * ((m : ℝ) - n) * Real.log 3| ≤
      1 + 2 * γ * Real.log 3 + 1 / 2 * Real.log (1 + Cm) := by
  have hs : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hs2 : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have e : Real.log (diffusiveTime M n / diffusiveTime M m) =
      -2 * ((m : ℝ) - n) * Real.log 3 + Real.log (sigmaBar M m / sigmaBar M n) := by
    unfold diffusiveTime
    have h3 : ∀ k : ℤ, (3 : ℝ) ^ (2 * k) ≠ 0 := fun k ↦ zpow_ne_zero _ (by norm_num)
    rw [Real.log_div (div_ne_zero (h3 n) hs.ne') (div_ne_zero (h3 m) hs2.ne'),
      Real.log_div (h3 n) hs.ne', Real.log_div (h3 m) hs2.ne', Real.log_div hs2.ne' hs.ne',
      Real.log_zpow, Real.log_zpow]
    push_cast
    ring
  rw [e]
  have h1 := abs_le.1 hσ
  rw [abs_le]
  constructor <;> nlinarith

end LagrangianIntermittency.PathMoments
