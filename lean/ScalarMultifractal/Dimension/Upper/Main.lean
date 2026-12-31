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
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.WeightedRecursion.Defs
import AnomalousScaling.FirstOrder.Good.Cubes
import ScalarMultifractal.Dimension.Upper.Block
import ScalarMultifractal.ExceptionalLeaves.Volume

/-! # The fractional moment at zero viscosity, without hypotheses

Source: `sections/05-dimension.tex:229, 269-285`. The bound of Lemma 5.6 for the exceptional leaves is put in the
form used by Lemma 5.7, and the bound (e.dm.frac.nu) at `ν = 0` is put in the form used by Theorem 3.3. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.WeightedRecursion
open scoped ENNReal NNReal

namespace ScalarMultifractal.Dimension.Upper

open Classical in
/-- Lemma 5.6, with a measurable majorant of the fraction of the exceptional leaves. -/
theorem exists_exceptionalLeaves_majorant (d : ℕ) (hd : 2 ≤ d) :
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 → ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 →
    ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ Λ : ℝ, 1 ≤ Λ → ∀ b : ℕ, ∀ ε₂ : ℝ, 0 < ε₂ →
    ∃ γ1 : ℝ, 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    let Mdep : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊
    ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 → ∀ K : ℕ, 10 ≤ K →
    let N : ℤ := n0 + K * (Mdep + b + 2 : ℕ)
    molecularRatio M.nu γ cstar (2 - N) ≤ 1 / blockLength κ γ →
    ∃ V : (ℤ → ShellField d) → ℝ≥0∞, AEMeasurable V M.P.toMeasure ∧
      ∫⁻ ω, V ω ∂M.P.toMeasure ≤ ENNReal.ofReal (16 * Real.exp (-(2 * Λ * K))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-n0)) fun y ↦
        if IsGoodLeaf M γ q Λ ε₂ (ε / 10) b Mdep n0 z K (latticePt (-n0) z + latticePt (-N) y) ω then 0 else 1) ≤ V ω := by
  intro cstar hcstar κ hκ q hq ε hε Λ hΛ b ε₂ hε₂
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, hγ1, H⟩ := ExceptionalLeaves.exceptional_volume_le d hd cstar hcstar κ hκ q hq ε hε Λ hΛ b ε₂ hε₂
  refine ⟨γ1, hγ1, ?_⟩
  intro γ hγ hle M hM hR Mdep n0 z hI K hK N hmol
  obtain ⟨hv, hV⟩ := H γ hγ hle M hM hR n0 z
    (neg_nonpos.1 (FirstOrder.foGood_scale_le (subset_closure.trans hI))) K hK hmol
  exact ⟨_, hv.ennreal_ofReal, hV, Eventually.of_forall fun _ ↦ le_rfl⟩

/-- The bound (e.dm.frac.nu) of Lemma 5.7 at `ν = 0`, at the depths `n₀ + K M_b`. -/
theorem exists_lintegral_block_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∀ q : ℝ, ∀ hq : 0 < q, q < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ C Λ : ℝ, ∃ b : ℕ, ∃ γ1 : ℝ, 0 < C ∧ 1 ≤ Λ ∧ 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
    ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ → ∀ K : ℕ, 10 ≤ K →
      ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0)
        (-(n0 + (K * (⌊Λ / (γ * Real.log 3)⌋₊ + b + 2) : ℕ))) (by omega) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((C / (volume (cube (latticePt (-n0) z) (-n0))).toReal) ^ q *
        (2 * Real.exp (-((1 - ε / 5) * (2 * Λ / (d + 2) * q * (1 - q)) * ((K : ℝ) - 2))) +
          16 * Real.exp (-(2 * (1 - q) * Λ * K)))) := by
  intro q hq hq1 ε hε hε4
  obtain ⟨kstar, -, H⟩ := block_fractional_moment_of_exceptionalLeaves d hd (exists_exceptionalLeaves_majorant d hd)
  obtain ⟨Ccmp, -, H⟩ := H cstar hcstar
  obtain ⟨C, hC, H⟩ := H κ hκ
  obtain ⟨Λ, hΛ, -, b, -, -, -, γ1, hγ1, -, H⟩ := H q hq hq1 ε hε hε4
  exact ⟨C, Λ, b, γ1, hC, hΛ, hγ1, fun γ hγ hle M hM hR n0 z hI μ hμ K hK ↦
    ((H γ hγ hle M hM hR n0 z hI).2 μ hμ).2.1 K hK⟩

end ScalarMultifractal.Dimension.Upper
