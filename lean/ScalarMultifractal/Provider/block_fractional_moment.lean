module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.energyTensor
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import ScalarMultifractal.Dimension.Upper.Block
import ScalarMultifractal.Dimension.Upper.Main

/-! # Proof of `block_fractional_moment`

Source: *The multifractal structure*, `sections/05-dimension.tex:95-105,269-275`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Lemma 5.7 (block fractional moment, `05-dimension.tex:95–105, 269–275`). The witnesses are ordered as the
source fixes them: `k_* ≥ 4` (AZ (5.4), `05-dimension.tex:95`) depends on `d` only; `C_cmp ≥ 1` (Lemma 5.3,
`05-dimension.tex:110`) on `d` and `c_*`; `C` (the constant of (e.dm.frac.nu), `05-dimension.tex:270`) on the
data `d, c_*, κ`. For every `q ∈ (0, 1)` and `ε ∈ (0, 1/4)` the parameters are fixed in the order of
(P1)–(P7): `Λ ≥ 1` with `log(2C_tot) ≤ (ε/10)ϖ` (P2); `b` the least integer `≥ k_* + 4` with
`3^{−bq/2} ≤ e^{−ϖ}` (P3); then `γ₁ ∈ (0, 1/256]` (P7). For `γ ≤ γ₁`, every law, every cell
`I₀ = 3^{−n₀}z + □_{−n₀}` with `closure I₀ ⊆ D`, every `K ≥ 10` and `N = n₀ + K M_b`: at the model's `ν > 0`
with `ϱ_{2−N}(ν) ≤ 1/h`, `⨍_P (tr 𝕐^{(0,ν)}_P)^q` is a.e. measurable and (e.dm.frac.nu) holds; at `ν = 0`
(`y_P = τ(P)/|P|`), for every `N ≥ n₀`, `⨍_P y_P^q` is a.e. measurable with finite expectation, (e.dm.frac.nu)
holds at `N = n₀ + K M_b`, and the expectation is nonincreasing in `N ≥ n₀`. -/
theorem block_fractional_moment (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ kstar : ℕ, 4 ≤ kstar ∧
    ∀ cstar : ℝ, (0 < cstar ∧ cstar ≤ 3 / 2) →
    ∃ Ccmp : ℝ, 1 ≤ Ccmp ∧
    ∀ κ : ℝ, (2 / 3 < κ ∧ κ < 1) →
    ∃ C : ℝ, 0 < C ∧
    ∀ q : ℝ, ∀ hq : 0 < q, q < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ Λ : ℝ, 1 ≤ Λ ∧
      Real.log (2 * (6 * 3 ^ d * Ccmp * (2 * d))) ≤ ε / 10 * (2 * Λ / (d + 2) * q * (1 - q)) ∧
    ∃ b : ℕ, kstar + 4 ≤ b ∧
      (3 : ℝ) ^ (-((b : ℝ) * q / 2)) ≤ Real.exp (-(2 * Λ / (d + 2) * q * (1 - q))) ∧
      (∀ b' : ℕ, kstar + 4 ≤ b' → b' < b →
        Real.exp (-(2 * Λ / (d + 2) * q * (1 - q))) < (3 : ℝ) ^ (-((b' : ℝ) * q / 2))) ∧
    ∃ γ1 : ℝ, 0 < γ1 ∧ γ1 ≤ 1 / 256 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      let h : ℝ := blockLength κ γ
      let Mdep : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊
      let Mb : ℕ := Mdep + b + 2
      let ϖ : ℝ := 2 * Λ / (d + 2) * q * (1 - q)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
      let bound : ℕ → ℝ := fun K ↦
        (C / (volume (cube (latticePt (-n0) z) (-n0))).toReal) ^ q *
          (2 * Real.exp (-((1 - ε / 5) * ϖ * ((K : ℝ) - 2))) +
            16 * Real.exp (-(2 * (1 - q) * Λ * K)))
      (∀ K : ℕ, 10 ≤ K → molecularRatio M.nu γ cstar (2 - (n0 + K * Mb)) ≤ 1 / h →
        let F : (ℤ → ShellField d) → ℝ := fun ω ↦
          cellAvg (cellIndex d (-(n0 + K * Mb)) (-n0)) fun y ↦
            Matrix.trace (energyTensor M 0 (cube (latticePt (-n0) z +
              latticePt (-(n0 + K * Mb)) y) (-(n0 + K * Mb))) ω) ^ q
        AEMeasurable F M.P.toMeasure ∧
          ∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure ≤ ENNReal.ofReal (bound K)) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        let F0 : (k : ℕ) → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
          cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0)
            (-(n0 + k)) (by omega)
        (∀ k : ℕ, AEMeasurable (F0 k) M.P.toMeasure ∧ ∫⁻ ω, F0 k ω ∂M.P.toMeasure < ⊤) ∧
        (∀ K : ℕ, 10 ≤ K →
          ∫⁻ ω, F0 (K * Mb) ω ∂M.P.toMeasure ≤ ENNReal.ofReal (bound K)) ∧
        ∀ k k' : ℕ, k ≤ k' →
          ∫⁻ ω, F0 k' ω ∂M.P.toMeasure ≤ ∫⁻ ω, F0 k ω ∂M.P.toMeasure :=
  Dimension.Upper.block_fractional_moment_of_exceptionalLeaves d hd
    (Dimension.Upper.exists_exceptionalLeaves_majorant d hd)

end

end ScalarMultifractal.Provider
