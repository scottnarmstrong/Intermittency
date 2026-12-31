module

import ScalarMultifractal.Provider.block_trace_moment
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.energyTensor

/-! # `block_trace_moment`

Source: *The multifractal structure*, `sections/05-dimension.tex:212-218`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Lemma 5.5 (one block, `05-dimension.tex:212–218`). For an order `q ∈ (0, 1)`, `ε ∈ (0, 1/4)` (`δ_b = ε/10`, P1), a
constant `C_cmp ≥ 1` (in Lemma 5.7 the constant of Lemma 5.3, selected before) and a height `Λ ≥ 1` with the (P2)
relation `log(2C_tot) ≤ (ε/10)ϖ`, `C_tot = 6·3^d C_cmp C_loc`, `C_loc = 2d` (the estimate at every `Λ ≥ 1` is
`block_trace_moment_general`), with `p_test = exp(−40(Λ + 1)/δ_b)` (P5), there is `γ′` (data, `ε` and the parameters)
such that for `γ ≤ γ′`, every law, every `m ∈ ℤ` with `ϱ_{m−M}(ν) ≤ 1/h` and every `x ∈ ℝ^d`,
`ℙ[⨍_{Q ∈ 𝒞_{m−2−M}(□_{m−2})} (tr 𝕐^{(m)}_{x+Q})^q > C_loc e^{−ϖ}] ≤ p_test/4`, the event being measurable (`x = 0`:
the cube `□_m`; general `x`: the cube `x + □_m` and its cells `x + Q`). -/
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
  by exact ScalarMultifractal.Provider.block_trace_moment d hd cstar hcstar κ hκ

end

end ScalarMultifractal
