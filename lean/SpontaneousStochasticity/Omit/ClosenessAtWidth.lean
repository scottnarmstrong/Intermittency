module

public import SpontaneousStochasticity.Omit.BoxCloseness
public import SpontaneousStochasticity.Interfaces.Omit
public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Omit.BlockResidual
import SpontaneousStochasticity.Omit.ClippingTail
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The order-eight comparison on the smaller omission window -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open CoarseObservables Blocks Grad Diffstat Compare
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Energy
open scoped ENNReal

/-- On the smaller omission window the actual neutral gradient average
follows the stationary clipped comparison gradient in order eight. -/
theorem exists_omission_closeness_at_width
    (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (Creg K1 cH Chom : ℝ)
    (hCreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1)
    (hChom : isOmissionHomogenizationConstant d Chom) :
    ∃ C : ℝ, 0 < C ∧ ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ gamma : ℝ, gamma ≤ gamma0 → IsContractionRegime gamma Creg →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ),
          let h := blockWidth c1 gamma
          let h₀ := omissionLowerWidth d Chom eps gamma
          let n₁ := m + omissionFirstWidth Chom eps
          IsActiveEnergyBlock gamma cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
          let κ := fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
          ∀ {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ),
          ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
          ∀ (ψ : ℝ → ℝ) (hcont : Continuous ψ) (hψ : ∀ t ≥ 0, ψ t ∈ Set.Icc (0 : ℝ) 1)
            (hzero : ∀ t ≥ 1, ψ t = 0), (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ψ t = 1) →
          let F := stationaryCorrection hP hκ ν e
          let Ft := comparisonCorrector hP ν m h h₀ hd hcont hψ hzero 1 (by simp) e
          let V := fun ω => omissionBoxAverage hP n₁ F ω - Ft ω
          MemLp V 8 P.toMeasure ∧ eLpNorm V 8 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt gamma) := by
  obtain ⟨A, hA, H⟩ :=
    exists_omission_block_residual d cstar hd hcstar Creg K1 cH Chom hCreg hconstants hChom
  let C := (4 / 3 * ‖EuclideanProjection.euclideanGradientProjection64 hd‖ + 1) * (2 * A)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro eps heps
  obtain ⟨gR, hgR, hgR32, hR⟩ := H eps heps
  obtain ⟨gY, hgY, _, hY⟩ := exists_omission_clipping_tail d cstar hcstar hd eps heps.1
  refine ⟨min gR gY, lt_min hgR hgY, (min_le_left _ _).trans hgR32, ?_⟩
  intro gamma hgamma hreg P hP ν m c1 h h₀ n₁ hblock κ ρ hκ e he ψ hcont hψ hzero hone F Ft V
  have hc1 : 0 < c1 := hblock.2.1
  have hK : 1 ≤ contractionBlockK K1 Creg cH := hreg.2.1.trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hc1le : c1 ≤ 1 := hblock.2.2.1.trans (inv_le_one_of_one_le₀ hK)
  have hh : 4 ≤ h := hblock.2.2.2.1
  have hh₀ : 1 ≤ h₀ := hblock.2.2.2.2.1
  have hq : (h₀ : ℝ) ≤ (h : ℝ) / 4 := by
    have H : 4 * (h₀ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hblock.2.2.2.2.2
    linarith only [H]
  obtain ⟨J, _, hJorth, hRm, hRnorm, hGm, hGnorm⟩ :=
    hR gamma (hgamma.trans (min_le_left _ _)) hreg P hP ν m c1 hblock hκ e he
  obtain ⟨hYm, hYnorm⟩ := hY gamma hreg.1 (hgamma.trans (min_le_right _ _)) P hP ν m c1 hc1 hc1le h₀
    hh₀ hh hq ψ hcont hψ hone
  obtain ⟨_, _, hVm, hVnorm, _⟩ :=
    omission_box_closeness hP ν m h h₀ n₁ e F J (stationaryCorrection_spec hP hκ ν e).1
      hJorth hd hcont hψ hzero hRm hYm hGm
  have hV : ((omissionBoxAverage hP n₁ F - Ft : ShellGradientL2 P) :
      ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] V := Lp.coeFn_sub _ _
  refine ⟨hVm.ae_eq hV, ?_⟩
  rw [← eLpNorm_congr_ae hV]
  apply hVnorm.trans
  let δ := eps * Real.sqrt gamma
  have hδ : 0 ≤ δ := mul_nonneg heps.1.le (Real.sqrt_nonneg _)
  have hsize := add_le_add hRnorm (mul_le_mul' hYnorm hGnorm)
  have hsize' : _ ≤ ENNReal.ofReal (2 * A * δ) := hsize.trans_eq (by
    rw [← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hA.le heps.1.le) (Real.sqrt_nonneg _)) (mul_nonneg hδ hA.le)]
    congr 1
    dsimp only [δ]
    ring)
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) hsize').trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [C, δ]
  ring

end SpontaneousStochasticity.Omit
