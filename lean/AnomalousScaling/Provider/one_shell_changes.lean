module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.condSlope
public import AnomalousScaling.Frozen.Defs.resampledSlope
public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AnomalousScaling.FirstOrder.OneShell5.Main

/-!
# Proposition 3.16: one-shell changes

Proof of `AnomalousScaling.one_shell_changes`: the combined theorem `AnomalousScaling.FirstOrder.fo_oneShell_changes`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

/-- AZ Proposition 3.16 (one-shell changes of the coarse slope). -/
theorem one_shell_changes (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    (∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
        L = residueScale n (blockLength κ M.gamma) r (b - 1) →
        L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
      ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
        Integrable (coarseSlope M hs i) M.P.toMeasure.completion ∧
        eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (condSlope M hs i ω)) 2
          M.P.toMeasure.completion ≤ ENNReal.ofReal (C * γ * blockLength κ γ ^ 4)) ∧
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
      ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) *
          M.P.toMeasure.completion⁻[fun ω' ↦ ∫⁻ j', ENNReal.ofReal
            (Book.Ch02.matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
              ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) M.P.toMeasure |
            sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (C * γ) * structureFunction M n e e' p L' :=
  AnomalousScaling.FirstOrder.fo_oneShell_changes d hd cstar hcstar κ hκ

end
end AnomalousScaling.Provider
