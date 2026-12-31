module

public import SpontaneousStochasticity.Omit.ClosenessAtWidth
public import SpontaneousStochasticity.Omit.SignedOrientation
import SpontaneousStochasticity.Omit.ClippedReflection

/-! # The neutral-to-comparison moving-box estimate in both signs -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Energy
open Blocks Grad Diffstat CoarseObservables Compare
open scoped ENNReal

/-- The neutral gradient in either orientation has the same order-eight
moving-box comparison with its corresponding clipped gradient. -/
theorem exists_omission_signed_closeness (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (Creg K1 cH Chom : ℝ)
    (hCreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1)
    (hChom : isOmissionHomogenizationConstant d Chom) :
    ∃ C : ℝ, 0 < C ∧ ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ),
          let h := blockWidth c1 γ
          let h₀ := omissionLowerWidth d Chom eps γ
          let n₁ := m + omissionFirstWidth Chom eps
          IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
          let κ := fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
          ∀ {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ),
          ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
          ∀ (ψ : ℝ → ℝ) (hc : Continuous ψ) (hp : ∀ t ≥ 0, ψ t ∈ Set.Icc (0 : ℝ) 1)
            (hz : ∀ t ≥ 1, ψ t = 0), (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ψ t = 1) →
          ∀ adjoint : Bool,
          let s : ℝ := if adjoint then -1 else 1
          let F := stationaryCorrection hP (omission_signed_stationary_skew hκ adjoint) ν e
          let Ft := comparisonCorrector hP ν m h h₀ hd hc hp hz s (by cases adjoint <;> simp [s]) e
          let V := fun ω => omissionBoxAverage hP n₁ F ω - Ft ω
          MemLp V 8 P.toMeasure ∧ eLpNorm V 8 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt γ) := by
  obtain ⟨C, hC, HC⟩ :=
    exists_omission_closeness_at_width d cstar hd hcstar Creg K1 cH Chom hCreg hconstants hChom
  refine ⟨C, hC, ?_⟩
  intro eps heps
  obtain ⟨γ₀, hg, hg32, H⟩ := HC eps heps
  refine ⟨γ₀, hg, hg32, ?_⟩
  intro γ hsmall hγ P hP ν m c1 h h₀ n₁ hblock κ ρ hκ e he ψ hc hp hz hone adjoint s F Ft V
  have Hplus := H γ hsmall hγ P hP ν m c1 hblock hκ e he ψ hc hp hz hone
  have hlt : h₀ < h := by
    have hlo := hblock.2.2.2.2.1
    have hhi := hblock.2.2.2.2.2
    omega
  have hnorm : eLpNorm V 8 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt γ) := by
    cases adjoint
    · have hF := stationaryCorrection_spec hP (omission_signed_stationary_skew hκ false) ν e
      change IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + (if false then -1 else 1 : ℝ) • κ ω 0) e F at hF
      simp only [Bool.false_eq_true, ite_false, one_smul] at hF
      have heq := (existsUnique_stationaryCorrection hP hκ ν e).unique hF
        (stationaryCorrection_spec hP hκ ν e)
      simpa only [V, Ft, s, Bool.false_eq_true, ite_false, heq] using Hplus.2
    · have hF := stationaryCorrection_spec hP (omission_signed_stationary_skew hκ true) ν e
      change IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + (if true then -1 else 1 : ℝ) • κ ω 0) e F at hF
      simp only [ite_true, neg_one_smul] at hF
      have heq := (existsUnique_stationaryCorrection hP (stationarySkewField_neg hκ) ν e).unique hF
        (stationaryCorrection_spec hP (stationarySkewField_neg hκ) ν e)
      change eLpNorm (fun ω => omissionBoxAverage hP n₁ F ω -
        comparisonCorrector hP ν m h h₀ hd hc hp hz (-1) (by simp) e ω) 8 P.toMeasure ≤ _
      rw [heq]
      exact (omission_clipped_box_adjoint_moment hP ν m h h₀ n₁ hlt hd e 8 hc hp hz hκ).le.trans Hplus.2
  exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, hnorm⟩

end SpontaneousStochasticity.Omit
