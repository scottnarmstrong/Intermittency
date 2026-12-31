module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.energyTensor
import ScalarMultifractal.BrownianTree.Block

/-! # One block (Lemma 5.5)

Source: `sections/05-dimension.tex:212-218`. The estimate at `p_test = exp(-40(Λ + 1)/δ_b)`, `δ_b = ε/10`,
from the one-block estimate for every `p_test > 0`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

/-- Lemma 5.5 (one block), in the form. -/
theorem block_trace_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q : ℝ, 0 < q → q < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∀ Ccmp : ℝ, 1 ≤ Ccmp → ∀ Λ : ℝ, 1 ≤ Λ →
    Real.log (2 * (6 * 3 ^ d * Ccmp * (2 * d))) ≤
      ε / 10 * (2 * Λ / (d + 2) * q * (1 - q)) →
    let ptest : ℝ := Real.exp (-(40 * (Λ + 1) / (ε / 10)))
    ∃ γ' : ℝ, 0 < γ' ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ' →
      let h : ℝ := blockLength κ γ
      let Mdep : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊
      let ϖ : ℝ := 2 * Λ / (d + 2) * q * (1 - q)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ m : ℤ, molecularRatio M.nu γ cstar (m - Mdep) ≤ 1 / h → ∀ x : Vec d,
        let F : (ℤ → ShellField d) → ℝ := fun ω ↦
          cellAvg (cellIndex d (m - 2 - Mdep) (m - 2)) fun y ↦
            Matrix.trace (energyTensor M m (cube (latticePt (m - 2 - Mdep) y) (m - 2 - Mdep))
              (ShellField.translateSequence x ω)) ^ q
        let A : Set (ℤ → ShellField d) := {ω | 2 * (d : ℝ) * Real.exp (-ϖ) < F ω}
        MeasurableSet A ∧ M.P.toMeasure A ≤ ENNReal.ofReal (ptest / 4) :=
  fun q hq hq1 ε _ _ _ _ Λ hΛ _ ↦
    BrownianTree.block_trace_moment_general d hd cstar hcstar κ hκ q hq hq1 Λ hΛ
      (Real.exp (-(40 * (Λ + 1) / (ε / 10)))) (Real.exp_pos _)

end ScalarMultifractal.Provider
