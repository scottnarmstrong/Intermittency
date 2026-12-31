module

public import SpontaneousStochasticity.Omit.BaseProjectionAtWidth
public import SpontaneousStochasticity.Omit.SignedOrientation
import SpontaneousStochasticity.Omit.AdjointAverage
import SpontaneousStochasticity.Riesz.EuclideanProjectionNorm

/-! # The common base projection moment at the smaller width -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Diffstat Blocks
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Energy Riesz
open scoped ENNReal

/-- The order-eight base projection error at the exact first width is
small in either orientation, with a dimension-dependent projection norm. -/
theorem exists_omission_signed_base_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (Creg K1 cH Chom : ℝ)
    (hCreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1)
    (hChom : isOmissionHomogenizationConstant d Chom) :
    ∃ C : ℝ, 0 < C ∧ ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ),
          let h₀ := omissionLowerWidth d Chom eps γ
          let n₁ := m + omissionFirstWidth Chom eps
          IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
          ∀ (e : Vec d), vecNormSq e = 1 → ∀ adjoint : Bool,
          let hk := omission_signed_stationary_skew
            (retainedShellSum_cutoff_isStationarySkewField hP m) adjoint
          let F := stationaryCorrection hP hk ν e
          let V := omissionBoxAverage hP n₁ F
          MemLp (⇑V) 8 P.toMeasure ∧
            eLpNorm (⇑V) 8 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt γ) := by
  obtain ⟨B, hB, HB⟩ :=
    exists_omission_base_projection_at_width d cstar hd hcstar Creg K1 cH Chom hCreg hconstants hChom
  let K := euclideanGradientProjectionLpNorm d 8
  let C := (1 + K.toReal) * B
  have hK : K ≠ ⊤ := (euclideanGradientProjectionLpNorm_lt_top hd (p := 8) (by norm_num) (by norm_num)).ne
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro eps heps
  obtain ⟨γ₀, hg, hg32, H⟩ := HB eps heps
  refine ⟨γ₀, hg, hg32, ?_⟩
  intro γ hsmall hγ P hP ν m c1 h₀ n₁ hblock e he adjoint hk F V
  obtain ⟨_, _, _, _, _, _, hnorm, _, _⟩ := H γ hsmall hγ P hP ν m c1 hblock e he
  let hbase := retainedShellSum_cutoff_isStationarySkewField hP m
  have hc : K * ENNReal.ofReal (B * eps * Real.sqrt γ) ≤ ENNReal.ofReal (C * eps * Real.sqrt γ) := by
    refine (mul_le_mul' (show K ≤ ENNReal.ofReal (1 + K.toReal) from by
      nth_rw 1 [← ENNReal.ofReal_toReal hK]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [C]
    ring
  have hnormV : eLpNorm (⇑V) 8 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt γ) := by
    cases adjoint
    · have hF := stationaryCorrection_spec hP hk ν e
      change IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) +
        (if false then -1 else 1 : ℝ) • retainedShellSum m ∅ ∅ ω 0) e F at hF
      simp only [Bool.false_eq_true, ite_false, one_smul] at hF
      have heq := (existsUnique_stationaryCorrection hP hbase ν e).unique hF
        (stationaryCorrection_spec hP hbase ν e)
      simpa only [V, heq] using hnorm.trans hc
    · have hF := stationaryCorrection_spec hP hk ν e
      change IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) +
        (if true then -1 else 1 : ℝ) • retainedShellSum m ∅ ∅ ω 0) e F at hF
      simp only [ite_true, neg_one_smul] at hF
      have heq := (existsUnique_stationaryCorrection hP (stationarySkewField_neg hbase) ν e).unique hF
        (stationaryCorrection_spec hP (stationarySkewField_neg hbase) ν e)
      dsimp only [V]
      rw [heq, omission_base_box_adjoint_moment hP m n₁ ν e 8]
      exact hnorm.trans hc
  exact ⟨hnormV.trans_lt ENNReal.ofReal_lt_top, hnormV⟩

end SpontaneousStochasticity.Omit
