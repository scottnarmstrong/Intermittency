module

public import SpontaneousStochasticity.Omit.UpperScales
public import Homogenization.Book.Ch02.HomogenizationError
import Algsuperdiff.Section3.Provider.BadEvents.TranslationCovariance
import SpontaneousStochasticity.Composite.CutoffDefectMoments
import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The defect on the cutoff tiles in the lower-depth estimate -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Section3 Homogenization Homogenization.Book.Ch02
open Homogenization.IndependentSums MeasureTheory
open scoped ENNReal

private theorem omission_cutoff_rare_le {E gamma : ℝ} (hE : 0 < E)
    (hg : 0 < gamma) (hg₁ : gamma ≤ 1) :
    Real.exp (-(E⁻¹ ^ 3 * gamma⁻¹)) ≤ E ^ 3 * Real.sqrt gamma := by
  let t := E⁻¹ ^ 3 * gamma⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have hexp : t ≤ Real.exp t := by linarith only [Real.add_one_le_exp t]
  have hsqrt : 0 < Real.sqrt gamma := Real.sqrt_pos.mpr hg
  have hgamma_sqrt : gamma ≤ Real.sqrt gamma := by
    calc
      gamma = Real.sqrt gamma * Real.sqrt gamma := (Real.mul_self_sqrt hg.le).symm
      _ ≤ Real.sqrt gamma * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hg₁) hsqrt.le
      _ = _ := mul_one _
  calc
    Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    _ ≤ t⁻¹ := inv_anti₀ ht hexp
    _ = E ^ 3 * gamma := by dsimp [t]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hgamma_sqrt (pow_nonneg hE.le _)

/-- The order-`p` moment of a squared real defect uses order `2p` of the
defect itself. -/
theorem omission_cutoff_sq_norm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (p : ℝ) (hp : 0 ≤ p) :
    eLpNorm (fun ω => X ω ^ (2 : ℕ)) (ENNReal.ofReal p) μ =
      eLpNorm X (ENNReal.ofReal (2 * p)) μ ^ (2 : ℕ) := by
  have h := eLpNorm_norm_rpow (μ := μ) (p := ENNReal.ofReal p) X hX (by norm_num : (0 : ℝ) < 2)
  rw [← ENNReal.ofReal_mul hp, mul_comm p, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast] at h
  simp only [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- The order-`p` moment of the squared cutoff error on a tile of scale
`m`, as used below the split in `sections/05-contraction.tex:226`.
The cutoff model's induction estimate is transported to the tile before
squaring, with the same parameter and real cutoff diffusivity. -/
theorem exists_omission_cutoff_tile_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ E : {E : ℝ // 1 ≤ E}, 15 * cstar⁻¹ ≤ (E : ℝ) ∧
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (gamma : ℝ), gamma ≤ ((E : ℝ)⁻¹) ^ 10 → gamma ≤ 1 / 32 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (nu : {v : ℝ // 0 < v}) (W : Homogenization.TriadicCube d),
        let M := CoarseObservables.cutoffABKModel P hP nu
        let m := W.scale
        let μ := (Cutoff.cutoffSampleLaw M).toMeasure
        let X := fun ω => HomogenizationErrorOnCube W (1 / 4) .infinity (.finite 2)
          (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω)
          (scalarMatrix (effectiveDiffusivity P hP m nu)) ^ (2 : ℕ)
        MemLp X (ENNReal.ofReal p) μ ∧ eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * gamma) := by
  obtain ⟨E, hE, hInduction⟩ := exists_omission_induction_envelope d cstar hcstar
  refine ⟨E, hE, ?_⟩
  intro p hp
  have hEp : 0 < (E : ℝ) := zero_lt_one.trans_le E.2
  have hp₂ : 1 ≤ 2 * p := by linarith only [hp]
  have hpp : 0 < 2 * p := zero_lt_one.trans_le hp₂
  let C₁ := gammaMomentConst 2 * (2 * p) ^ (2 : ℝ)⁻¹
  let C₂ := gammaMomentConst (1 / 2) * (2 * p) ^ ((1 / 2 : ℝ))⁻¹
  have hC₁ : 0 < C₁ := mul_pos (gammaMomentConst_pos (by norm_num)) (Real.rpow_pos_of_pos hpp _)
  have hC₂ : 0 < C₂ := mul_pos (gammaMomentConst_pos (by norm_num)) (Real.rpow_pos_of_pos hpp _)
  let C := C₁ * ((E : ℝ) * 4) + C₂ * (16 * (E : ℝ) ^ 3)
  have hC : 0 < C := add_pos (mul_pos hC₁ (by positivity)) (mul_pos hC₂ (by positivity))
  refine ⟨C ^ 2, sq_pos_of_pos hC, ?_⟩
  intro gamma hgammaE hgamma32 P hP nu W M m μ X
  have hg : 0 < gamma := M.shellPrefix.gamma_pos
  have hc : Disorder.cstar M = cstar := CoarseObservables.cutoffABKModel_cstar P hP nu
  let s : {s : ℝ // 0 < s} := ⟨1 / 4, by norm_num⟩
  have hs : (s : ℝ) ∈ Set.Icc (8 * M.gamma) 1 :=
    ⟨by change 8 * gamma ≤ 1 / 4; linarith only [hgamma32], by norm_num [s]⟩
  let B := Observable.cutoffHomogenizationError M m s
  have hB := Observable.measurable_cutoffHomogenizationError M m s
  have hdef := hInduction M hc hgammaE m (s : ℝ) hs
  have hB₀ : ∀ ω, 0 ≤ B ω := Observable.cutoffHomogenizationError_nonneg M m s
  have hnorm := Composite.composite_eLpNorm_twoTerm hB₀
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2) hp₂ hdef
  have hs_inv : (s : ℝ)⁻¹ = 4 := by norm_num [s]
  rw [hs_inv, show (4 : ℝ) ^ 2 = 16 by norm_num] at hnorm
  have hL : eLpNorm B (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal (C * Real.sqrt gamma) := by
    refine hnorm.trans (ENNReal.ofReal_le_ofReal ?_)
    have hrare := omission_cutoff_rare_le hEp hg (hgamma32.trans (by norm_num))
    change C₁ * ((E : ℝ) * 4 * Real.sqrt gamma) +
      C₂ * (16 * Real.exp (-(((E : ℝ)⁻¹) ^ 3 * gamma⁻¹))) ≤ C * Real.sqrt gamma
    calc
      _ ≤ C₁ * ((E : ℝ) * 4 * Real.sqrt gamma) + C₂ * (16 * ((E : ℝ) ^ 3 * Real.sqrt gamma)) := by
        gcongr
      _ = _ := by dsimp only [C]; ring
  let z := triadicCubeShift W
  let Bz := B ∘ Cutoff.translateCutoffSample z
  have hmp : MeasurePreserving (Cutoff.translateCutoffSample z) μ μ :=
    ⟨Cutoff.measurable_translateCutoffSample z, Cutoff.map_translateCutoffSample_cutoffSampleLaw M z⟩
  have hBz : eLpNorm Bz (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal (C * Real.sqrt gamma) := by
    rw [eLpNorm_comp_measurePreserving hB.aestronglyMeasurable hmp]
    exact hL
  have hX : X =ᵐ[μ] fun ω => Bz ω ^ (2 : ℕ) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (Observable.cutoffHomogenizationError_ae_eq_homogenizationErrorOnCube M m s)] with ω hw
    dsimp only [X, Bz, Function.comp_apply, B]
    rw [Provider.BadEvents.homogenizationErrorOnCube_translateCutoffSample, hw]
    rfl
  have hfinal : eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C ^ (2 : ℕ) * gamma) := by
    rw [eLpNorm_congr_ae hX, omission_cutoff_sq_norm (hB.comp hmp.measurable).aestronglyMeasurable p
      (zero_le_one.trans hp)]
    calc
      _ ≤ ENNReal.ofReal (C * Real.sqrt gamma) ^ (2 : ℕ) := pow_le_pow_left' hBz _
      _ = _ := by
        rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt hg.le]
  exact ⟨hfinal.trans_lt ENNReal.ofReal_lt_top, hfinal⟩

end SpontaneousStochasticity.Omit
