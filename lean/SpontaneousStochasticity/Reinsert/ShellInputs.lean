module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Blocks.CenterTails
import SpontaneousStochasticity.Blocksetup.ContractionShells

/-! # The two shell ranges in the reinsertion load -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Blocks Interfaces.Blocksetup
open Algsuperdiff.Section3.Cutoff
open scoped ENNReal

/-- The two derivative-gauge bounds and the lower-band supremum bound of
sections/05-contraction.tex:313–319, from the shell band estimates. -/
theorem reinsertion_shell_inputs
    (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      Creg * Real.sqrt gamma0 + gamma0 ≤ 1 / 4 ∧ 8 * gamma0 ≤ 1 / 128 ∧
    ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (gamma c1 : ℝ), gamma ≤ gamma0 → IsContractionRegime gamma Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
    Interfaces.Energy.IsActiveEnergyBlock gamma cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h0 →
    ∀ (z : Vec d) (j : ℤ), m ≤ j → j ≤ m + 3 →
    let U := openCube z ((3 : ℝ) ^ j)
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let h := blockWidth c1 gamma
    let lo := fun ω => finiteShellIncrement ω m (m + h0)
    let hi := fun ω => finiteShellIncrement ω (m + h0) (m + h)
    let Hlo := fun ω => forcingHolderGauge m σ U (lo ω)
    let Hhi := fun ω => forcingHolderGauge m σ U (hi ω)
    let Slo := fun ω => skewSupNorm U (lo ω)
    AEMeasurable Hlo P.toMeasure ∧
      (∫⁻ ω, (Hlo ω) ^ p ∂P.toMeasure) ^ p⁻¹ ≤ ENNReal.ofReal (C * Real.sqrt gamma) ∧
      AEMeasurable Hhi P.toMeasure ∧
      (∫⁻ ω, (Hhi ω) ^ p ∂P.toMeasure) ^ p⁻¹ ≤
        ENNReal.ofReal (C * Real.sqrt gamma * (3 : ℝ) ^ (-h0)) ∧
      MemLp Slo (ENNReal.ofReal p) P.toMeasure ∧
      ENNReal.ofReal σ⁻¹ * eLpNorm Slo (ENNReal.ofReal p) P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (gamma * (h0 : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨gamma0, hg₀, hg₀₃₂, hreg₀, hsmall₀, hmom⟩ :=
    Blocksetup.contractionShellsStmt_cond d cstar hd hcstar Creg hreg K1 cH henergy
  refine ⟨gamma0, hg₀, hg₀₃₂, hreg₀, hsmall₀, ?_⟩
  intro p hp
  obtain ⟨C, hC, hCmom⟩ := hmom p hp
  refine ⟨C, hC, ?_⟩
  intro gamma c1 hγ hγreg P hP ν m h0 hact z j hj hj' U σ h lo hi Hlo Hhi Slo
  rcases hact with ⟨hstart, hc1, hc1K, hh4, hh0, hh0h⟩
  have hh0le : h0 ≤ h := by change 4 * h0 ≤ h at hh0h; omega
  have hh0lt : h0 < h := by change 4 * h0 ≤ h at hh0h; omega
  have hK : 1 ≤ contractionBlockK K1 Creg cH := by
    obtain ⟨_, _, _, _, _, hCreg, _⟩ := hreg
    exact hCreg.trans ((le_max_left Creg cH⁻¹).trans (le_max_right _ _))
  have hc1le : c1 ≤ 1 := hc1K.trans (inv_le_one_of_one_le₀ hK)
  have hγle : gamma ≤ 1 := hγ.trans (hg₀₃₂.trans (by norm_num))
  have hwidth := (blockWidth_scale_bounds hγreg.1 hγle hc1le h0 hh0).1
  have hact : Interfaces.Energy.IsActiveEnergyBlock gamma cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h0 :=
    ⟨hstart, hc1, hc1K, hh4, hh0, hh0h⟩
  obtain ⟨hloMeas, hlo, hloMem, hloSup⟩ :=
    hCmom gamma c1 hγ hγreg P hP ν m h0 hact 0 h0 (by omega) (by omega)
      hh0le hwidth z j hj hj'
  obtain ⟨hhiMeas, hhi, _, _⟩ :=
    hCmom gamma c1 hγ hγreg P hP ν m h0 hact h0 h (by omega) hh0lt
      (le_refl h) hwidth z j hj hj'
  simp only [add_zero, neg_zero, zpow_zero, mul_one, sub_zero] at hloMeas hlo hloMem hloSup
  exact ⟨hloMeas, hlo, hhiMeas, hhi, hloMem, hloSup⟩

end SpontaneousStochasticity.Reinsert
