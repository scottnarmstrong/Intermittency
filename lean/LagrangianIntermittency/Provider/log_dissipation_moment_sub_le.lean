module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Similarity.Moments.Main

/-! Proof of the theorem `LagrangianIntermittency.log_dissipation_moment_sub_le` (Theorem 3.9,
`sections/01-statements.tex:220-226`): the statement is `limomA_target` (Steps 0-3 of `04-similarity.tex:17-43` and
the molecular form `04-similarity.tex:45`, proved in `Similarity/Moments/Main.lean`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem log_dissipation_moment_sub_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧
    (∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ 0 ≤ CR ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ∀ q : ℝ, 1 ≤ q → q ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height M.nu γ cstar m n
        let Y : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m) ^ q) ∂M.P.toMeasure
        (∀ y ∈ cellIndex d n (m - 2),
          AEMeasurable (fun ω ↦ dissipation M m (cube (latticePt n y) n) ξ ω) M.P.toMeasure) ∧
        0 < Y ∧ Y < ⊤ ∧
        |Real.log Y.toReal - 2 * q * (q - 1) / (d + 2) * H| ≤
          CR * (q + q ^ 2 * H / blockLength κ γ)) ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₁ C : ℝ, 0 < γ₁ ∧ 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ∀ q : ℝ, 1 ≤ q → q ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let Y : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m) ^ q) ∂M.P.toMeasure
        0 < Y ∧ Y < ⊤ ∧
        |Real.log Y.toReal - 2 * q * (q - 1) / (d + 2) * (γ * (m - n) * Real.log 3)| ≤
          C * (q + q ^ 2 * γ * (m - n) / blockLength κ γ) :=
  LagrangianIntermittency.limomA_target d hd cstar hcstar κ hκ

end

end LagrangianIntermittency.Provider
