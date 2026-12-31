module

public import SpontaneousStochasticity.Omit.BaseEnergyShift
public import SpontaneousStochasticity.Omit.CoarseTileMoment
public import SpontaneousStochasticity.Omit.SignedOrientation
import SpontaneousStochasticity.Blocksetup.CutoffEllipticity
import SpontaneousStochasticity.Fixed.Membership

/-! # The uniform coarse oscillation of the signed base correctors -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open Algsuperdiff.Section4.Support Interfaces.Energy Grad Diffstat Blocks
open scoped ENNReal

/-- Above the base cutoff, each signed stationary corrector has a
uniform order-12 normalized oscillation bound on every shifted cube. -/
theorem exists_omission_base_coarse_tile (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m ℓ : ℤ), m ≤ ℓ → ∀ (e z : Vec d), vecNormSq e = 1 →
        ∀ adjoint : Bool,
        let _k := retainedShellSum (d := d) m ∅ ∅
        let hk := omission_signed_stationary_skew (retainedShellSum_cutoff_isStationarySkewField hP m) adjoint
        let F := stationaryCorrection hP hk ν e
        let U := openCube z ((3 : ℝ) ^ ℓ)
        ∃ V : ShellSequence d → ℝ, MemLp V 12 P.toMeasure ∧
          eLpNorm V 12 P.toMeasure ≤ ENNReal.ofReal C ∧
          ∀ᵐ ω ∂P.toMeasure, ∀ u : H1Function U, isBlockPotentialOn e F ω u →
            (3 : ℝ) ^ (-ℓ) * normalizedL2On U (fun x => u.toFun x - volumeAverage U u.toFun) ≤ V ω := by
  obtain ⟨Ce, hCe, HE⟩ := exists_omission_coarse_tile_moment d
  obtain ⟨gD, CD, hgD, hgD32, hCD, HD⟩ := exists_omission_cutoff_energy_shift d cstar hcstar
  obtain ⟨gL, hgL, hgL32, HL⟩ := Blocksetup.block_cutoff_inverse_ellipticity_moments_cond
    Fixed.fixedCutoffIStmt_holds d cstar hcstar
  obtain ⟨CL, hCL, HL⟩ := HL 24 (by norm_num)
  refine ⟨min gD gL, Ce * (1 + CL) * CD, lt_min hgD hgL, (min_le_left _ _).trans hgD32, by positivity, ?_⟩
  intro γ hγ hsmall P hP ν m ℓ hℓ e z he adjoint k hk F U
  have hL := HL γ hγ (hsmall.trans (min_le_right _ _)) P hP ν m ℓ hℓ z adjoint
  rw [ENNReal.ofReal_ofNat] at hL
  let σ := effectiveDiffusivity P hP m ν
  let D := fun ω => blockNormalizedEnergy ν σ U (blockGradientRealization e F ω)
  have hD₆₄ : MemLp D 64 P.toMeasure ∧ eLpNorm D 64 P.toMeasure ≤ ENNReal.ofReal CD := by
    have H := HD γ hγ (hsmall.trans (min_le_left _ _)) P hP ν m ℓ hℓ e z he
    let hk₀ := retainedShellSum_cutoff_isStationarySkewField hP m
    cases adjoint
    · have hF := stationaryCorrection_spec hP hk ν e
      change IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + (if false then -1 else 1 : ℝ) • k ω 0) e F at hF
      simp only [Bool.false_eq_true, ite_false, one_smul] at hF
      have heq := (existsUnique_stationaryCorrection hP hk₀ ν e).unique hF
        (stationaryCorrection_spec hP hk₀ ν e)
      simpa only [D, heq] using H.1
    · have hF := stationaryCorrection_spec hP hk ν e
      change IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + (if true then -1 else 1 : ℝ) • k ω 0) e F at hF
      simp only [ite_true, neg_one_smul] at hF
      have heq := (existsUnique_stationaryCorrection hP (stationarySkewField_neg hk₀) ν e).unique hF
        (stationaryCorrection_spec hP (stationarySkewField_neg hk₀) ν e)
      simpa only [D, heq] using H.2
  have hD : MemLp D 24 P.toMeasure := hD₆₄.1.mono_exponent (by norm_num)
  have hDn : eLpNorm D 24 P.toMeasure ≤ ENNReal.ofReal CD :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (24 : ℝ≥0∞) ≤ 64)).trans hD₆₄.2
  have hF := stationaryCorrection_spec hP hk ν e
  have hcoef : (fun ω => Interfaces.Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) + k ω 0)) =
      fun ω => ν.1 • (1 : Mat d) + (if adjoint then -1 else 1 : ℝ) • k ω 0 :=
    funext fun ω => omission_orientation_eq adjoint ν _ (retainedShellSum_skew m ∅ ∅ ω 0)
  change IsShellStationaryGradient P
    (fun ω => ν.1 • (1 : Mat d) + (if adjoint then -1 else 1 : ℝ) • k ω 0) e F at hF
  rw [← hcoef] at hF
  have hsol := (ae_omission_signed_potential hP (retainedShellSum_cutoff_isStationarySkewField hP m)
    ν e adjoint F hF).mono fun ω hω => (hω z ℓ).2
  exact HE hP ν σ z ℓ k (retainedShellSum_skew m ∅ ∅) adjoint e F hCL.le hL.1 hL.2 hD hDn hsol

end SpontaneousStochasticity.Omit
