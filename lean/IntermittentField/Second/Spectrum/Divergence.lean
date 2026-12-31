module

public import IntermittentField.Second.Spectrum.Struct

import IntermittentField.Second.Spectrum.Smooth
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# `f_* ≡ 0` makes `𝖪` divergence free (`sections/10-second.tex:99`)

If `f_*` vanishes identically then (e.second.spectrum) gives `Σ_l p_l K̂_{ab,lc}(p) = 0`, hence
`Σ_l ∂_l 𝖪_{ab,lc} = 0` by uniqueness of the Fourier transform.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- Uniqueness of the Fourier transform for continuous compactly supported functions. -/
private theorem sospec_eq_zero_of_fourier {g : Vec d → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (hc : ∀ p : Vec d, ∫ z, Real.cos (p ⬝ᵥ z) * g z = 0)
    (hsn : ∀ p : Vec d, ∫ z, Real.sin (p ⬝ᵥ z) * g z = 0) : g = 0 := by
  have hi : Integrable g := hg.integrable_of_hasCompactSupport hs
  have := isFiniteMeasure_withDensity_ofReal (μ := volume) hi.hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal (μ := volume) hi.neg.hasFiniteIntegral
  have heq : volume.withDensity (fun z ↦ ENNReal.ofReal (g z)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (-g z)) := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    set p : Vec d := fun i ↦ L (Pi.single i 1) with hp
    have hL : ∀ z, L z = p ⬝ᵥ z := fun z ↦ by
      conv_lhs => rw [pi_eq_sum_univ' z]
      simp [hp, dotProduct, mul_comm]
    have hint : ∀ h : Vec d → ℝ, Continuous h → Integrable h →
        Integrable fun z ↦ (ENNReal.ofReal (h z)).toReal • Complex.exp (L z * Complex.I) := by
      intro h hh hhi
      refine hhi.norm.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
      · exact ((ENNReal.measurable_ofReal.comp hh.measurable).ennreal_toReal.aestronglyMeasurable).smul
          (by fun_prop : Continuous fun z ↦ Complex.exp (L z * Complex.I)).aestronglyMeasurable
      · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, ENNReal.toReal_ofReal',
          Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
    simp only [charFunDual_apply]
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun z ↦ ENNReal.ofReal (g z))
        (ENNReal.measurable_ofReal.comp hg.measurable)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul (f := fun z ↦ ENNReal.ofReal (-g z))
        (ENNReal.measurable_ofReal.comp hg.neg.measurable)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← sub_eq_zero,
      ← integral_sub (hint g hg hi) (hint (fun z ↦ -g z) hg.neg hi.neg)]
    have hpt : ∀ z, (ENNReal.ofReal (g z)).toReal • Complex.exp (L z * Complex.I) -
        (ENNReal.ofReal (-g z)).toReal • Complex.exp (L z * Complex.I) =
        ((Real.cos (p ⬝ᵥ z) * g z : ℝ) : ℂ) +
          ((Real.sin (p ⬝ᵥ z) * g z : ℝ) : ℂ) * Complex.I := by
      intro z
      rw [← sub_smul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal',
        max_zero_sub_max_neg_zero_eq_self, hL, Complex.exp_mul_I, Complex.real_smul]
      push_cast
      ring
    have hcc : Integrable fun z ↦ Real.cos (p ⬝ᵥ z) * g z :=
      ((Real.continuous_cos.comp (continuous_const.dotProduct continuous_id)).mul
        hg).integrable_of_hasCompactSupport hs.mul_left
    have hss : Integrable fun z ↦ Real.sin (p ⬝ᵥ z) * g z :=
      ((Real.continuous_sin.comp (continuous_const.dotProduct continuous_id)).mul
        hg).integrable_of_hasCompactSupport hs.mul_left
    simp only [hpt]
    rw [integral_add hcc.ofReal (hss.ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, hc, hsn]
    simp
  have hae := (withDensity_eq_iff (ENNReal.measurable_ofReal.comp hg.measurable).aemeasurable
    (ENNReal.measurable_ofReal.comp hg.neg.measurable).aemeasurable
    hi.lintegral_lt_top.ne).1 heq
  refine (Continuous.ae_eq_iff_eq volume hg continuous_const).1 ?_
  filter_upwards [hae] with z hz
  have h := congrArg ENNReal.toReal hz
  simp only [Function.comp_apply, ENNReal.toReal_ofReal'] at h
  have := max_zero_sub_max_neg_zero_eq_self (g z)
  rw [h, Pi.neg_apply, sub_self] at this
  exact this.symm

variable {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

/-- If `f_* ≡ 0` then `Σ_l ∂_l 𝖪_{ab,lc} = 0` (`sections/10-second.tex:99`). -/
theorem sospec_K_div (hs : PointRangeDependence M) (hR : IsRotationInvariant M) (hd : 2 ≤ d)
    (h0 : ∀ t, sospecF μ₀ hd t = 0) (a b c : Fin d) (z : Vec d) :
    ∑ l, fderiv ℝ (sospecK μ₀ a b l c) z (Pi.single l 1) = 0 := by
  have hK : ∀ l, ContDiff ℝ 2 (sospecK μ₀ a b l c) := fun l ↦ sospec_K_contDiff hlaw a b l c
  have hKs : ∀ l, HasCompactSupport (sospecK μ₀ a b l c) := fun l ↦
    sospec_K_compactSupport hlaw hs a b l c
  have hD : ∀ l, Continuous fun z ↦ fderiv ℝ (sospecK μ₀ a b l c) z (Pi.single l 1) := fun l ↦
    ((hK l).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDs : ∀ l, HasCompactSupport fun z ↦ fderiv ℝ (sospecK μ₀ a b l c) z (Pi.single l 1) :=
    fun l ↦ (hKs l).fderiv_apply ℝ _
  have hsum : HasCompactSupport fun z ↦
      ∑ l, fderiv ℝ (sospecK μ₀ a b l c) z (Pi.single l 1) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (Real.sqrt d)) fun z hz ↦
      Finset.sum_eq_zero fun l _ ↦ ?_
    have : tsupport (sospecK μ₀ a b l c) ⊆ closedBall 0 (Real.sqrt d) := by
      refine closure_minimal (fun w hw ↦ ?_) isClosed_closedBall
      by_contra h
      rw [mem_closedBall_zero_iff, not_le] at h
      exact hw (sospec_K_support hlaw (h.le.trans (sospec_norm_le_vecNorm w)) hs a b l c)
    rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hz (this h)]
    rfl
  -- the two parts of the Fourier transform, after one integration by parts
  have hspec : ∀ p : Vec d, ∑ l, p l * sospecKhat μ₀ a b l c p = 0 := by
    intro p
    by_cases hp : p = 0
    · simp [hp]
    have hN : Book.Ch02.vecNorm p ≠ 0 :=
      ((norm_pos_iff.2 hp).trans_le (sospec_norm_le_vecNorm p)).ne'
    have h := sospec_structure hlaw hs hR hd p hp a b c
    rw [h0, zero_mul] at h
    have h' := congrArg (Book.Ch02.vecNorm p * ·) h
    simp only [Finset.mul_sum, mul_zero] at h'
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans h'
    field_simp
  have hodd : ∀ (p : Vec d) l, ∫ w, Real.sin (p ⬝ᵥ w) * sospecK μ₀ a b l c w = 0 := by
    intro p l
    have := integral_neg_eq_self
      (fun w : Vec d ↦ Real.sin (p ⬝ᵥ w) * sospecK μ₀ a b l c w) volume
    simp only [dotProduct_neg, Real.sin_neg, sospec_K_neg hlaw hR, neg_mul, integral_neg] at this
    linarith
  have hibp : ∀ (p : Vec d) l,
      (∫ w, Real.cos (p ⬝ᵥ w) * fderiv ℝ (sospecK μ₀ a b l c) w (Pi.single l 1)) = 0 ∧
      (∫ w, Real.sin (p ⬝ᵥ w) * fderiv ℝ (sospecK μ₀ a b l c) w (Pi.single l 1)) =
        -(p l * sospecKhat μ₀ a b l c p) := by
    intro p l
    set P : Vec d →L[ℝ] ℝ := ∑ i, p i • ContinuousLinearMap.proj i with hP
    have hPa : ∀ w, P w = p ⬝ᵥ w := fun w ↦ by simp [hP, dotProduct]
    have hPs : P (Pi.single l 1) = p l := by rw [hPa]; simp
    have hcos : ∀ w, HasFDerivAt (fun w ↦ Real.cos (p ⬝ᵥ w)) (-Real.sin (p ⬝ᵥ w) • P) w := by
      intro w
      simp only [← hPa]
      exact P.hasFDerivAt.cos
    have hsin : ∀ w, HasFDerivAt (fun w ↦ Real.sin (p ⬝ᵥ w)) (Real.cos (p ⬝ᵥ w) • P) w := by
      intro w
      simp only [← hPa]
      exact P.hasFDerivAt.sin
    have hc : Continuous fun w : Vec d ↦ Real.cos (p ⬝ᵥ w) :=
      Real.continuous_cos.comp (continuous_const.dotProduct continuous_id)
    have hsn : Continuous fun w : Vec d ↦ Real.sin (p ⬝ᵥ w) :=
      Real.continuous_sin.comp (continuous_const.dotProduct continuous_id)
    have key : ∀ (φ ψ : Vec d → ℝ), Continuous φ → Continuous ψ →
        (∀ w, HasFDerivAt φ (ψ w • P) w) →
        ∫ w, φ w * fderiv ℝ (sospecK μ₀ a b l c) w (Pi.single l 1) =
          -(p l * ∫ w, ψ w * sospecK μ₀ a b l c w) := by
      intro φ ψ hφ hψ hder
      have hd' : ∀ w, fderiv ℝ φ w (Pi.single l 1) = ψ w * p l := fun w ↦ by
        rw [(hder w).fderiv]
        simp [hPs]
      rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := φ)
        (g := sospecK μ₀ a b l c)]
      · simp only [hd']
        rw [← integral_const_mul]
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
          change ψ w * p l * _ = p l * (ψ w * _)
          ring)
      · simp only [hd']
        exact ((hψ.mul continuous_const).mul (hK l).continuous).integrable_of_hasCompactSupport
          (hKs l).mul_left
      · exact (hφ.mul (hD l)).integrable_of_hasCompactSupport (hDs l).mul_left
      · exact sospec_integrable_mul_K hlaw hs a b l c hφ
      · exact fun w _ ↦ (hder w).differentiableAt
      · exact fun w _ ↦ ((hK l).differentiable (by norm_num)) w
    constructor
    · rw [key _ (fun w ↦ -Real.sin (p ⬝ᵥ w)) hc hsn.neg hcos]
      simp only [neg_mul, integral_neg, hodd, neg_zero, mul_zero]
    · exact key _ (fun w ↦ Real.cos (p ⬝ᵥ w)) hsn hc hsin
  have hint : ∀ (φ : Vec d → ℝ), Continuous φ → ∀ l, Integrable fun w ↦
      φ w * fderiv ℝ (sospecK μ₀ a b l c) w (Pi.single l 1) := fun φ hφ l ↦
    (hφ.mul (hD l)).integrable_of_hasCompactSupport (hDs l).mul_left
  refine congrFun (sospec_eq_zero_of_fourier (continuous_finsetSum _ fun l _ ↦ hD l) hsum
    (fun p ↦ ?_) (fun p ↦ ?_)) z
  · simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun l _ ↦ hint _ (by fun_prop) l]
    exact Finset.sum_eq_zero fun l _ ↦ (hibp p l).1
  · simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun l _ ↦ hint _ (by fun_prop) l]
    simp only [fun l ↦ (hibp p l).2, Finset.sum_neg_distrib, hspec, neg_zero]

/-- If `f_* ≡ 0` then `Σ_l ∂_v ∂_l 𝖪_{ab,lc}(0) = 0`. -/
theorem sospec_K_div_fderiv (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) (h0 : ∀ t, sospecF μ₀ hd t = 0) (a b c : Fin d) (v : Vec d) :
    ∑ l, fderiv ℝ (fderiv ℝ (sospecK μ₀ a b l c)) 0 v (Pi.single l 1) = 0 := by
  have h : ∀ l, HasFDerivAt (fun z ↦ fderiv ℝ (sospecK μ₀ a b l c) z (Pi.single l 1))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1 : Vec d)).comp
        (fderiv ℝ (fderiv ℝ (sospecK μ₀ a b l c)) 0)) 0 := fun l ↦ by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (sospecK μ₀ a b l c)) :=
      (sospec_K_contDiff hlaw a b l c).fderiv_right (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1 : Vec d)).hasFDerivAt.comp (0 : Vec d)
      (h1.differentiable one_ne_zero 0).hasFDerivAt
  have hs' := HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ h l
  simp only [sospec_K_div hlaw hs hR hd h0] at hs'
  have := congrArg (fun T : Vec d →L[ℝ] ℝ ↦ T v) (hs'.unique (hasFDerivAt_const (0 : ℝ) (0 : Vec d)))
  simpa using this

end IntermittentField
