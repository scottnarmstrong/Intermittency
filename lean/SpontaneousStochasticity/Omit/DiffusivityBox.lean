module

public import SpontaneousStochasticity.Omit.BoxCloseness
public import SpontaneousStochasticity.Omit.ComparisonMeanFlux
import SpontaneousStochasticity.Omit.DiffusivityReadout
import SpontaneousStochasticity.Compare.ClassAdmission

/-! # The diffusivity comparison from the stationary box fluxes -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory Compare Grad Diffstat EuclideanProjection
open scoped ENNReal InnerProductSpace

/-- The box flux comparison bounds the scalar diffusivity error. The
neutral mean flux and the comparison mean flux are both evaluated on
the actual stationary carrier. -/
theorem omission_diffusivity_from_box {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h h₀ n : ℤ)
    (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1) (F J : ShellGradientL2 P)
    (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hJ : J ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ)
    (sn : ℝ) (hJn : (∫ ω, J ω ∂P.toMeasure) = sn • HilbertVec.ofVec e)
    (hd : 2 ≤ d) {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hψ : ∀ t ≥ 0, ψ t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, ψ t = 0)
    {κt : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκt : Blocks.IsStationarySkewField P κt ρ)
    (hEq : ∀ ω x, κt ω x = (effectiveDiffusivity P hP m ν : ℝ) •
      clippedUpperBlock P hP ν m h h₀ hd ψ ω x) :
    let G := fun ω => HilbertVec.ofVec e + omissionBoxAverage hP n F ω
    let B := Blocks.normalizedUpperBlock P hP ν m h h₀
    let Bt := clippedUpperBlock P hP ν m h h₀ hd ψ
    let Y := fun ω => matrixFrobeniusNorm (Bt ω 0 - B ω 0)
    let R := omissionBoxResidual hP ν m h h₀ n e F J
    MemLp R 8 P.toMeasure → MemLp Y 16 P.toMeasure → MemLp G 16 P.toMeasure →
    ∀ Bnd : ℝ, 0 ≤ Bnd →
      eLpNorm R 8 P.toMeasure + eLpNorm Y 16 P.toMeasure * eLpNorm G 16 P.toMeasure ≤ ENNReal.ofReal Bnd →
      let σ := (effectiveDiffusivity P hP m ν : ℝ)
      let st := shellEffectiveConductivity (shellSkewCoeffLaw P σ hκt)
      |sn - st| ≤ (2 * ((4 / 3) * ‖euclideanGradientProjection64 hd‖) + 1) * Bnd * σ := by
  intro G B Bt Y R hR hY hG Bnd hBnd hsize σ st
  let K := clippedUpperBlockOperator hP ν m h h₀ hd hcont hψ hzero
  let op := shellBoundedCoefficientOperator K
  let Ft := comparisonCorrector hP ν m h h₀ hd hcont hψ hzero 1 (by simp) e
  let α := stationaryFullGradient P e (omissionBoxAverage hP n F)
  let αt := stationaryFullGradient P e Ft
  let Φ := σ⁻¹ • omissionBoxAverage hP n J
  let Φt := αt + op αt
  let Z := Φ - Φt
  let V := omissionBoxAverage hP n F - Ft
  let H := Φ - (α + op α)
  let C := (4 / 3) * ‖euclideanGradientProjection64 hd‖
  obtain ⟨hHL, hHnorm, hVL, hVnorm, hid⟩ :=
    omission_box_closeness hP ν m h h₀ n e F J hF hJ hd hcont hψ hzero hR hY hG
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hT : ∀ᵐ ω ∂P.toMeasure, ‖K ω‖ ≤ 1 := by
    filter_upwards [ae_clippedUpperBlockOperator hP ν m h h₀ hd hcont hψ hzero] with ω hω
    rw [hω, norm_shellSkewOperator_eq_matrixOperatorNorm]
    exact (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans
      ((clippedUpperBlock_frobenius_le hP ν m h h₀ hd hψ hzero ω 0).trans
        ((comparisonRadius_le_tenth hd).trans (by norm_num)))
  have hZa : ∀ᵐ ω ∂P.toMeasure, Z ω = V ω + K ω (V ω) + H ω := by
    have hz : Z = V + op V + H := hid
    filter_upwards [Lp.coeFn_add (V + op V) H, Lp.coeFn_add V (op V),
      ae_shellBoundedCoefficientOperator_apply K V] with ω h₁ h₂ h₃
    rw [hz, h₁, Pi.add_apply, h₂, Pi.add_apply, h₃]
  have hZ := omission_expected_flux_difference_bound (by norm_num : (0 : ℝ) ≤ 1) hVL hHL
    ((Lp.memLp Z).integrable (by norm_num)) hT hZa
  have hHlp : lpNorm (⇑H) 8 P.toMeasure ≤ Bnd := by
    rw [← ENNReal.toReal_ofReal hBnd, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hHnorm.trans hsize)
  have hVlp : lpNorm (⇑V) 8 P.toMeasure ≤ C * Bnd := by
    have hc : 0 ≤ C := by dsimp only [C]; positivity
    rw [← ENNReal.toReal_ofReal (mul_nonneg hc hBnd), ← toReal_eLpNorm]
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_mul hc]
    exact hVnorm.trans (mul_le_mul_right hsize _)
  have hM : (∫ ω, Z ω ∂P.toMeasure) = (σ⁻¹ * (sn - st)) • HilbertVec.ofVec e := by
    have hΦi := (Lp.memLp Φ).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hΦti := (Lp.memLp Φt).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    change (∫ ω, (Φ - Φt : ShellGradientL2 P) ω ∂P.toMeasure) = _
    rw [integral_congr_ae (Lp.coeFn_sub Φ Φt)]
    change (∫ ω, Φ ω - Φt ω ∂P.toMeasure) = _
    rw [integral_sub hΦi hΦti,
      integral_congr_ae (Lp.coeFn_smul σ⁻¹ (omissionBoxAverage hP n J))]
    change (∫ ω, σ⁻¹ • omissionBoxAverage hP n J ω ∂P.toMeasure) - (∫ ω, Φt ω ∂P.toMeasure) = _
    rw [integral_smul, omissionBoxAverage_integral hP n J, hJn]
    have ht := omission_comparison_normalized_mean_flux hP ν m h h₀ hd hcont hψ hzero e hκt hEq
    change (∫ ω, Φt ω ∂P.toMeasure) = (σ⁻¹ * st) • HilbertVec.ofVec e at ht
    rw [ht, smul_smul, mul_sub, sub_smul]
  rw [hM, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hσ.le),
    he, mul_one, show (1 : ℝ) + 1 = 2 by norm_num] at hZ
  have hb : σ⁻¹ * |sn - st| ≤ (2 * C + 1) * Bnd := by
    rw [add_mul, one_mul, mul_assoc]
    exact hZ.trans (add_le_add (mul_le_mul_of_nonneg_left hVlp (by norm_num)) hHlp)
  have hlast := mul_le_mul_of_nonneg_right hb hσ.le
  rwa [mul_comm σ⁻¹ _, mul_assoc, inv_mul_cancel₀ hσ.ne', mul_one] at hlast

end SpontaneousStochasticity.Omit
