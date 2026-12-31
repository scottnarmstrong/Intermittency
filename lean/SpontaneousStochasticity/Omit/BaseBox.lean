module

public import SpontaneousStochasticity.Omit.FluxEstimate
public import SpontaneousStochasticity.Omit.FluxProjection
import SpontaneousStochasticity.Riesz.SharpStationaryBound
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The unperturbed cutoff flux and its moving-average gradient -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open CoarseObservables Blocks Grad Diffstat Interfaces.Energy Compare Riesz
open scoped ENNReal InnerProductSpace

private theorem omission_upper_of_zero_width {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ShellSequence d) :
    normalizedUpperBlock P hP ν m 0 0 ω = 0 := by
  funext x
  simp [normalizedUpperBlock, finiteShellIncrement_apply]

private theorem omission_derivative_of_zero_field {d : ℕ} (n : ℤ) :
    blockDerivativeSize n 0 (0 : Vec d → Mat d) = 0 := by
  have hn : 0 < (3 : ℝ) ^ n := by positivity
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  have hQ : (0 : Vec d) ∈ Q := by
    change (0 : Vec d) ∈ openCube 0 ((3 : ℝ) ^ n)
    rw [Classical.openCube_eq_supBall 0 hn]
    exact Metric.mem_ball_self (half_pos hn)
  let : Nonempty Q := ⟨⟨0, hQ⟩⟩
  have hD₁ : ShellField.matrixDerivativeNorm (0 : ShellField.MatrixDerivative d) = 0 :=
    le_antisymm matrixDerivativeNorm_zero_le (ShellField.matrixDerivativeNorm_nonneg _)
  have hD₂ : ShellField.matrixSecondDerivativeNorm (0 : ShellField.MatrixSecondDerivative d) = 0 :=
    le_antisymm matrixSecondDerivativeNorm_zero_le (ShellField.matrixSecondDerivativeNorm_nonneg _)
  unfold blockDerivativeSize
  change _ * (⨆ x : Q, _) + _ * (⨆ x : Q, _) = _
  simp [fderiv_zero, hD₁, hD₂]

/-- At zero upper skew, project the normalized averaged flux to recover
the base gradient error with the negative sign in
sections/05-contraction.tex:276. The flux residual uses only the
base-field defect, its normalized inverse ellipticity, and its energy. -/
theorem exists_omission_base_box_projection (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (hP : ShellLaw d gamma cstar P) (hg : 0 < gamma) (ν : {v : ℝ // 0 < v}) (m n : ℤ) (e : Vec d),
      let hκ := retainedShellSum_cutoff_isStationarySkewField hP m
      let F := stationaryCorrection hP hκ ν e
      let σ := (effectiveDiffusivity P hP m ν : ℝ)
      let M := cutoffABKModel P hP ν
      let μ := (cutoffSampleLaw M).toMeasure
      let Q := originCube d n
      let L := fun ω : CutoffSample d => σ *
        (lambdaSq Q (1 / 4) (.finite 2) (coefficientCutoffTriadicCoeffFamily M m ω))⁻¹
      let E := fun ω : CutoffSample d => HomogenizationErrorOnCube Q (1 / 4) (.finite 2) (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix σ)
      let D := fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ n))
        (blockGradientRealization e F ω)
      ∀ {δ A : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ A →
      eLpNorm L 32 μ ≤ ENNReal.ofReal A → eLpNorm E 32 μ ≤ ENNReal.ofReal (A * δ) →
      MemLp D 64 P.toMeasure → eLpNorm D 64 P.toMeasure ≤ ENNReal.ofReal A →
      ∃ (J r : ShellGradientL2 P), (J : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
        shellSkewFlux ν (fun ω x => retainedShellSum m ∅ ∅ ω x) (fun ω => HilbertVec.ofVec e + F ω) ∧
        (r : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] omissionBoxResidual hP ν m 0 0 n e F J ∧
        let V := omissionBoxAverage hP n F
        V = -comparisonProjection P r ∧ MemLp (⇑V) 8 P.toMeasure ∧
          eLpNorm (⇑V) 8 P.toMeasure ≤ euclideanGradientProjectionLpNorm d 8 *
            ENNReal.ofReal (C * (1 + 4 * A) ^ 4 * δ) ∧
          MemLp (⇑r) 8 P.toMeasure ∧ eLpNorm (⇑r) 8 P.toMeasure ≤ ENNReal.ofReal (C * (1 + 4 * A) ^ 4 * δ) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hres⟩ := exists_omission_stationary_residual_moment d hd
  refine ⟨C, hC, ?_⟩
  intro gamma cstar P hP hg ν m n e hκ F σ M μ Q L E D δ A hδ hδ₁ hA hL hE hD hDnorm
  have hF := stationaryCorrection_spec hP hκ ν e
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨J, hJ, hJorth⟩ := exists_omission_stationary_flux hP hκ ν.1 σ ν.2 hσ e F n hF hD
  have hκ' : IsStationarySkewField P (fun ω x => retainedShellSum (m + 0) (Finset.Ioc m (m + 0)) ∅ ω x)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ m) := by simpa only [add_zero, Finset.Ioc_self] using hκ
  have hF' : stationaryCorrection hP hκ' ν e = F := by
    apply (existsUnique_stationaryCorrection hP hκ ν e).unique _ hF
    simpa only [add_zero, Finset.Ioc_self] using stationaryCorrection_spec hP hκ' ν e
  have hH : eLpNorm (fun ω => blockDerivativeSize n 0 (normalizedUpperBlock P hP ν m 0 0 ω))
      32 P.toMeasure ≤ ENNReal.ofReal (A * δ) := by
    simp only [omission_upper_of_zero_width, omission_derivative_of_zero_field]
    change eLpNorm (0 : ShellSequence d → ℝ) 32 P.toMeasure ≤ _
    rw [eLpNorm_zero]
    exact zero_le
  have hJ' : (J : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      shellSkewFlux ν (fun ω x => retainedShellSum (m + 0) (Finset.Ioc m (m + 0)) ∅ ω x)
        (fun ω => HilbertVec.ofVec e + stationaryCorrection hP hκ' ν e ω) := by
    simpa only [add_zero, Finset.Ioc_self, hF'] using hJ
  obtain ⟨hR, hRnorm⟩ := hres hP hg ν m 0 0 n le_rfl le_rfl e hκ' J hJ' hδ hδ₁ hA hH hL hE
    (by simpa only [hF'] using
      (eLpNorm_le_eLpNorm_of_exponent_le (p := 32) (q := 64) (by norm_num)).trans hDnorm)
  rw [hF'] at hR hRnorm
  let R := omissionBoxResidual hP ν m 0 0 n e F J
  have hR₂ : MemLp R 2 P.toMeasure := hR.mono_exponent (by norm_num)
  let r := hR₂.toLp R
  let V := omissionBoxAverage hP n F
  let ec := Lp.const (p := 2) P.toMeasure (HilbertVec.ofVec e)
  let Φ := σ⁻¹ • omissionBoxAverage hP n J
  let S := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  refine ⟨J, r, hJ, hR₂.coeFn_toLp, ?_⟩
  have hΦ : Φ ∈ Sᗮ := Sᗮ.smul_mem σ⁻¹ ((omissionBoxAverage_preserves hP n J).2 hJorth)
  have hV : V ∈ S := (omissionBoxAverage_preserves hP n F).1 hF.1
  have hec : ec ∈ Sᗮ := omission_constant_orthogonal hP (HilbertVec.ofVec e) _ (Lp.coeFn_const _ _ _)
  have hr : r = Φ - (ec + V) := by
    apply Lp.ext
    filter_upwards [hR₂.coeFn_toLp, Lp.coeFn_sub Φ (ec + V), Lp.coeFn_add ec V,
      Lp.coeFn_smul σ⁻¹ (omissionBoxAverage hP n J),
      Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e)] with ω h₁ h₂ h₃ h₄ h₅
    change r ω = (Φ - (ec + V) : ShellGradientL2 P) ω
    rw [h₁, h₂, Pi.sub_apply, h₃, Pi.add_apply, h₄, Pi.smul_apply, h₅]
    unfold R omissionBoxResidual shellSkewOperator
    simp [omission_upper_of_zero_width, V, σ]
  have hzero {z : ShellGradientL2 P} (hz : z ∈ Sᗮ) : comparisonProjection P z = 0 := by
    change z ∈ S.starProjection.toLinearMap.ker
    rwa [Submodule.ker_starProjection]
  have hv : V = -comparisonProjection P r := by
    rw [hr, map_sub, map_add, hzero hΦ, hzero hec, zero_add, zero_sub, neg_neg]
    exact (S.starProjection_eq_self_iff.mpr hV).symm
  have hr₈ : MemLp (⇑r) 8 P.toMeasure := hR.ae_eq hR₂.coeFn_toLp.symm
  have hp := shellPotentialProjection_memLp_eLpNorm_le_LpNorm hd hP (p := 8) (by norm_num)
    r (by simpa only [ENNReal.ofReal_ofNat] using hr₈)
  rw [ENNReal.ofReal_ofNat] at hp
  have heNorm : eLpNorm (⇑V) 8 P.toMeasure = eLpNorm (⇑(comparisonProjection P r)) 8 P.toMeasure := by
    rw [hv, eLpNorm_congr_ae (Lp.coeFn_neg (comparisonProjection P r)), eLpNorm_neg]
  have hrnorm : eLpNorm (⇑r) 8 P.toMeasure ≤ ENNReal.ofReal (C * (1 + 4 * A) ^ 4 * δ) :=
    (eLpNorm_congr_ae hR₂.coeFn_toLp).le.trans hRnorm
  exact ⟨hv, heNorm.trans_lt hp.1.eLpNorm_lt_top,
    heNorm.le.trans (hp.2.trans (mul_le_mul_right hrnorm _)), hr₈, hrnorm⟩

end SpontaneousStochasticity.Omit
