module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma0Sq
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.hasLaw_compFlow_sub
import MatrixChaos.Frozen.identDistrib_compE_brownianSL
import MatrixChaos.Frozen.integral_frobNorm_rpow_brownianSL_le
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # One-point laws and moments of the composition flow

`sections/07-pf-composition.tex:28`: `φ_{s,t}(y) - y` is centred Gaussian with the standard deviation
`condSigma Q γ s t` (`(e.comp.onepoint)`), so `E|Y_s(y)| ≤ |y| + a`, and `E|E_s(y)|_F` is bounded uniformly in
`y` by the law of `E_s(y)` (`identDistrib_compE_brownianSL`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The standard deviation `(½γσ₀²(e^{-2s} - e^{-2t}))^{1/2}` of one coordinate of `φ_{s,t}(y) - y`. -/
@[expose] noncomputable def condSigma (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (γ : ℝ) (s t : ℝ≥0) : ℝ :=
  Real.sqrt (1 / 2 * γ * compSigma0Sq Q * (Real.exp (-2 * s) - Real.exp (-2 * t)))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ}

/-- The law of `φ_{s,t}(y)`: for a bounded measurable test `h`, `E h(φ_{s,t}(y))` is the Gaussian
average `∫ h(y + σ z) dz`. -/
theorem integral_comp_compFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) {s t : ℝ≥0}
    (hst : s ≤ t) (y : EuclideanSpace ℝ (Fin d)) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : Measurable h) :
    ∫ ω, h (φ s t ω y) ∂P =
      ∫ z, h (y + condSigma Q γ s t • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hl := (hasLaw_compFlow_sub hd hQ hW hγ hφ hst y).2
  have h1 := hl.integral_comp (f := fun w => h (y + w)) (hh.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  have h2 : ∀ ω, (fun w => h (y + w)) (φ s t ω y - y) = h (φ s t ω y) := fun ω => by simp
  simp only [Function.comp_def, h2] at h1
  have hm : Measurable fun w : EuclideanSpace ℝ (Fin d) => h (y + w) :=
    hh.comp (measurable_const.add measurable_id)
  rw [h1, integral_map (by fun_prop) hm.aestronglyMeasurable]
  rfl

/-- `E|Y_s(y)| ≤ |y| + a` with `a` independent of `y`, and `Y_s(y)` is integrable. -/
theorem exists_integral_norm_compInvFlow_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) (s : ℝ≥0) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ y : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖compInvFlow φ 0 s ω y‖) P ∧
        ∫ ω, ‖compInvFlow φ 0 s ω y‖ ∂P ≤ a + ‖y‖ := by
  set γ₀ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hm : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) γ₀ :=
    IsGaussian.integrable_id.norm
  refine ⟨|condSigma Q γ 0 s| * ∫ z, ‖z‖ ∂γ₀, by positivity, fun y => ?_⟩
  have hl := (hasLaw_compFlow_sub hd hQ hW hγ hφ (s := 0) (t := s) zero_le y).1
  have hint : Integrable (fun ω => ‖compInvFlow φ 0 s ω y - y‖) P := by
    refine hl.integrable_comp (f := fun w => ‖w‖) ?_
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, norm_smul, condSigma] using hm.const_mul |condSigma Q γ 0 s|
  have hmeas : AEStronglyMeasurable (fun ω => ‖compInvFlow φ 0 s ω y‖) P := by
    have := (hl.aemeasurable.add_const y).norm
    simpa using this.aestronglyMeasurable
  have hle : ∀ ω, ‖compInvFlow φ 0 s ω y‖ ≤ ‖y‖ + ‖compInvFlow φ 0 s ω y - y‖ := fun ω => by
    have := norm_le_insert' (compInvFlow φ 0 s ω y) y
    linarith [norm_sub_rev (compInvFlow φ 0 s ω y) y]
  have hint2 : Integrable (fun ω => ‖compInvFlow φ 0 s ω y‖) P :=
    ((integrable_const ‖y‖).add hint).mono' hmeas (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle ω)
  refine ⟨hint2, ?_⟩
  have hex : ∫ ω, ‖compInvFlow φ 0 s ω y - y‖ ∂P = |condSigma Q γ 0 s| * ∫ z, ‖z‖ ∂γ₀ := by
    have := hl.integral_comp (f := fun w => ‖w‖) (by fun_prop)
    simp only [Function.comp_def] at this
    rw [this, integral_map (by fun_prop) (by fun_prop)]
    simp only [norm_smul, integral_const_mul, condSigma, Real.norm_eq_abs]
    rfl
  calc _ ≤ ∫ ω, (‖y‖ + ‖compInvFlow φ 0 s ω y - y‖) ∂P :=
        integral_mono hint2 ((integrable_const _).add hint) hle
    _ = _ := by rw [integral_add (integrable_const _) hint, hex]; simp [add_comm]

/-- Each coordinate of `Y_s(y)` is integrable. -/
theorem integrable_compInvFlow_apply (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) (s : ℝ≥0)
    (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Integrable (fun ω => compInvFlow φ 0 s ω y j) P := by
  obtain ⟨a, -, hY⟩ := exists_integral_norm_compInvFlow_le hd hQ hW hγ hφ s
  have hl := (hasLaw_compFlow_sub hd hQ hW hγ hφ (s := 0) (t := s) zero_le y).1
  have hm : AEStronglyMeasurable (fun ω => compInvFlow φ 0 s ω y j) P := by
    have h1 : AEMeasurable (fun ω => compInvFlow φ 0 s ω y) P := by
      simpa using hl.aemeasurable.add_const y
    exact ((EuclideanSpace.proj j).continuous.measurable.comp_aemeasurable h1).aestronglyMeasurable
  exact (hY y).1.mono' hm (ae_of_all _ fun ω => PiLp.norm_apply_le _ _)

/-- `E|E_s(y)|_F` is bounded uniformly in `y` (law of `E_s(y)` and `(e.bm.moments)`). -/
theorem exists_integral_frobNorm_compE_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) (s : ℝ≥0) :
    ∃ K : ℝ, ∀ y : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => frobNorm (compE φ 0 s ω y)) P ∧
        ∫ ω, frobNorm (compE φ 0 s ω y) ∂P ≤ K := by
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ := exists_isSlBrownian hd (σS2 := 1 / 2) (σΩ2 := 1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨hi, hb⟩ := integral_frobNorm_rpow_brownianSL_le hd hG₀ (q := 2) le_rfl
    (Real.toNNReal γ * s)
  refine ⟨1 + (d : ℝ) ^ ((2 : ℝ) / 2) * Real.exp (2 * (2 - 1) * (Real.toNNReal γ * s : ℝ≥0) / 2),
    fun y => ?_⟩
  have hid0 := identDistrib_compE_brownianSL hd hQ hW hγ hφ hG₀ s y
  have hid := hid0.comp (continuous_frobNorm_rpow (d := d) (by norm_num : (0 : ℝ) ≤ 2)).measurable
  have hI2 : Integrable (fun ω => frobNorm (compE φ 0 s ω y) ^ (2 : ℝ)) P :=
    hid.integrable_iff.2 hi
  have hfm : Measurable (frobNorm (d := d)) := by
    simpa using (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one).measurable
  have hmeas : AEStronglyMeasurable (fun ω => frobNorm (compE φ 0 s ω y)) P :=
    (hfm.comp_aemeasurable hid0.aemeasurable_fst).aestronglyMeasurable
  have hle : ∀ ω, frobNorm (compE φ 0 s ω y) ≤ 1 + frobNorm (compE φ 0 s ω y) ^ (2 : ℝ) := fun ω => by
    rw [Real.rpow_two]; nlinarith [sq_nonneg (frobNorm (compE φ 0 s ω y) - 1)]
  have hint : Integrable (fun ω => frobNorm (compE φ 0 s ω y)) P :=
    ((integrable_const (1 : ℝ)).add hI2).mono' hmeas (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (frobNorm_nonneg _)]; exact hle ω)
  refine ⟨hint, ?_⟩
  have h := hid.integral_eq
  simp only [Function.comp_def] at h
  calc _ ≤ ∫ ω, (1 + frobNorm (compE φ 0 s ω y) ^ (2 : ℝ)) ∂P :=
        integral_mono hint ((integrable_const _).add hI2) hle
    _ = 1 + ∫ ω, frobNorm (compE φ 0 s ω y) ^ (2 : ℝ) ∂P := by
        rw [integral_add (integrable_const _) hI2]; simp
    _ ≤ _ := by rw [h]; linarith

end MatrixChaos
