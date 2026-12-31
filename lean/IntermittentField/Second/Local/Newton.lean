module

public import IntermittentField.Second.Local.Whole
public import IntermittentField.Second.Repr.Kernel

import IntermittentField.Second.Local.Heat
import IntermittentField.Second.Spectrum.Smooth
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The Newton kernel as a time integral, and `𝖩^∞` as a Newton integral

`𝖭(w) = (∂_kΓ)(x - w)` is the time integral of the derivative of the heat kernel. Hence
`∫ 𝖭 ∇·(𝖪_s(y - ·)) = 𝖩^∞_s(y - x)` (`sections/10-second.tex:126`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix Real Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

/-- `𝖭(w) = (2π)^{-d} ∫_0^∞ ∫ p_k sin(p·(w - x)) e^{-t|p|²} dp dt`, with the inner integral
computed. -/
private theorem soloc_kernel_time (hd : 2 ≤ d) (k : Fin d) {x w : Vec d} (h : w ≠ x) :
    IntegrableOn (fun t : ℝ ↦ π ^ ((d : ℝ) / 2) * ((w - x) k / 2) * t ^ (-(d : ℝ) / 2 - 1) *
      rexp (-((w - x) ⬝ᵥ (w - x)) / (4 * t))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), π ^ ((d : ℝ) / 2) * ((w - x) k / 2) * t ^ (-(d : ℝ) / 2 - 1) *
      rexp (-((w - x) ⬝ᵥ (w - x)) / (4 * t)) = (2 * π) ^ d * sorepr_kernel k x w := by
  set v : Vec d := w - x with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 h
  have hr : 0 < Book.Ch02.vecNorm v := soloc_vecNorm_pos hv0
  have hvv : v ⬝ᵥ v = Book.Ch02.vecNorm v ^ 2 := (soloc_vecNorm_sq v).symm
  have hd1 : (1 : ℝ) < (d : ℝ) / 2 + 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hT := soloc_time hd1 (b := v ⬝ᵥ v / 4) (by rw [hvv]; positivity)
  have e : EqOn (fun t : ℝ ↦ π ^ ((d : ℝ) / 2) * (v k / 2) * t ^ (-(d : ℝ) / 2 - 1) *
      rexp (-(v ⬝ᵥ v) / (4 * t)))
      (fun t ↦ π ^ ((d : ℝ) / 2) * (v k / 2) *
        (t ^ (-((d : ℝ) / 2 + 1)) * rexp (-(v ⬝ᵥ v / 4) / t))) (Ioi 0) := by
    intro t _
    simp only []
    rw [show -((d : ℝ) / 2 + 1) = -(d : ℝ) / 2 - 1 by ring,
      show -(v ⬝ᵥ v) / (4 * t) = -(v ⬝ᵥ v / 4) / t by ring]
    ring
  refine ⟨IntegrableOn.congr_fun (hT.1.const_mul _) e.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, hT.2, add_sub_cancel_right]
  have : NeZero d := ⟨by omega⟩
  have hΓ : Real.Gamma ((d : ℝ) / 2 + 1) = (d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith : (d : ℝ) / 2 ≠ 0)
  have hΓ0 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have harea : SpontaneousStochasticity.Newton.newtonSphereArea d =
      2 * π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    rw [SpontaneousStochasticity.Newton.newtonSphereArea, measureReal_def,
      EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by rw [hΓ]; have := (by omega : 0 < d); positivity), hΓ,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    rw [show (1 : ℝ) / 2 * d = (d : ℝ) / 2 by ring]
    field_simp
  have hN : sorepr_kernel k x w =
      (SpontaneousStochasticity.Newton.newtonSphereArea d)⁻¹ *
        ((Book.Ch02.vecNorm v ^ d)⁻¹ * v k) := by
    rfl
  have hpow : (1 / (v ⬝ᵥ v / 4)) ^ ((d : ℝ) / 2) = 2 ^ d / Book.Ch02.vecNorm v ^ d := by
    rw [one_div_div, hvv, show (4 : ℝ) / Book.Ch02.vecNorm v ^ 2 =
      (2 / Book.Ch02.vecNorm v) ^ 2 by rw [div_pow]; norm_num,
      ← Real.rpow_natCast (2 / Book.Ch02.vecNorm v) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring, Real.rpow_natCast, div_pow]
  have hπ : (π : ℝ) ^ d = π ^ ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add pi_pos, add_halves, Real.rpow_natCast]
  have hπ0 : (π : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  rw [hpow, hN, harea, mul_pow, hπ]
  field_simp

variable {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

/-- **`𝖩^∞` as a Newton integral**: `∫ 𝖭(w) ∑_l ∂_{w_l} 𝖪_{ab,le}((y - w)/s) dw = 𝖩^∞_s(y - x)_{ab}`. -/
theorem soloc_newton (hs : PointRangeDependence M) (hR : IsRotationInvariant M) (hd : 2 ≤ d)
    (k e : Fin d) {s : ℝ} (hs0 : 0 < s) (x y : Vec d) (a b : Fin d) :
    ∫ w, sorepr_kernel k x w * ∑ l, fderiv ℝ
        (fun w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w))) w (Pi.single l 1) =
      soloc_Jinf μ₀ hd k e s (y - x) a b := by
  set G : Fin d → Vec d → ℝ := fun l w ↦ sospecK μ₀ a b l e (s⁻¹ • (y - w)) with hG
  have hGc : ∀ l, ContDiff ℝ 1 (G l) := fun l ↦
    ((sospec_K_contDiff hlaw a b l e).of_le one_le_two).comp
      ((contDiff_const.sub contDiff_id).const_smul _)
  have hGs : ∀ l, HasCompactSupport (G l) := fun l ↦
    (sospec_K_compactSupport hlaw hs a b l e).comp_homeomorph
      ((Homeomorph.subLeft y).trans (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs0.ne')))
  set DG : Fin d → Vec d → ℝ := fun l w ↦ fderiv ℝ (G l) w (Pi.single l 1) with hDG
  have hDGc : ∀ l, Continuous (DG l) := fun l ↦
    ((hGc l).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDGs : ∀ l, HasCompactSupport (DG l) := fun l ↦ (hGs l).fderiv_apply ℝ _
  set h : Vec d → ℝ := fun w ↦ ∑ l, DG l w with hh
  have hhc : Continuous h := continuous_finsetSum _ fun l _ ↦ hDGc l
  have hhi : Integrable h := integrable_finsetSum _ fun l _ ↦
    (hDGc l).integrable_of_hasCompactSupport (hDGs l)
  have hhs : HasCompactSupport h := by
    have : HasCompactSupport (∑ l, DG l) :=
      Finset.sum_induction _ HasCompactSupport (fun _ _ ↦ HasCompactSupport.add)
        HasCompactSupport.zero fun l _ ↦ hDGs l
    have e : (∑ l, DG l) = h := funext fun w ↦ by simp [hh]
    rwa [e] at this
  -- the transform of `h`
  set Kh : Fin d → Vec d → ℝ := fun l p ↦ s ^ d * sospecKhat μ₀ a b l e (s • p) with hKh
  have hdot : ∀ y : Vec d, Continuous fun p : Vec d ↦ p ⬝ᵥ y := fun y ↦ by
    unfold dotProduct; fun_prop
  have htr : ∀ (l : Fin d) (p : Vec d), ∫ w, G l w * cos (p ⬝ᵥ (w - x)) =
      cos (p ⬝ᵥ (y - x)) * Kh l p := by
    intro l p
    set K : Vec d → ℝ := fun u ↦ sospecK μ₀ a b l e (s⁻¹ • u) with hK
    have hKc : Continuous K := (sospec_K_contDiff hlaw a b l e).continuous.comp
      (continuous_const_smul _)
    have hKs : HasCompactSupport K := (sospec_K_compactSupport hlaw hs a b l e).comp_homeomorph
      (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs0.ne'))
    have hKeven : ∀ u, K (-u) = K u := fun u ↦ by
      simp only [hK, smul_neg, sospec_K_neg hlaw hR]
    have hcos : ∫ u : Vec d, cos (p ⬝ᵥ u) * K u = Kh l p := by
      have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Vec d)))
        (fun u : Vec d ↦ cos (p ⬝ᵥ u) * K u) s (hR := hs0.le)
      rw [Module.finrank_fin_fun, smul_eq_mul] at h
      have e1 : ∀ v : Vec d, cos (p ⬝ᵥ (s • v)) * K (s • v) =
          cos ((s • p) ⬝ᵥ v) * sospecK μ₀ a b l e v := by
        intro v
        simp only [hK, inv_smul_smul₀ hs0.ne', dotProduct_smul, smul_dotProduct]
      simp only [e1] at h
      rw [hKh]
      simp only [sospecKhat]
      rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs0.ne'), one_mul]
    have hsin : ∫ u : Vec d, sin (p ⬝ᵥ u) * K u = 0 := by
      have h := integral_neg_eq_self (fun u : Vec d ↦ sin (p ⬝ᵥ u) * K u) volume
      simp only [dotProduct_neg, sin_neg, hKeven, neg_mul] at h
      rw [integral_neg] at h
      linarith
    have hci : Integrable fun u : Vec d ↦ cos (p ⬝ᵥ u) * K u :=
      ((Real.continuous_cos.comp (by unfold dotProduct; fun_prop :
        Continuous fun u : Vec d ↦ p ⬝ᵥ u)).mul hKc).integrable_of_hasCompactSupport hKs.mul_left
    have hsi : Integrable fun u : Vec d ↦ sin (p ⬝ᵥ u) * K u :=
      ((Real.continuous_sin.comp (by unfold dotProduct; fun_prop :
        Continuous fun u : Vec d ↦ p ⬝ᵥ u)).mul hKc).integrable_of_hasCompactSupport hKs.mul_left
    rw [← integral_sub_left_eq_self (fun w ↦ G l w * cos (p ⬝ᵥ (w - x))) volume y]
    have e2 : ∀ u : Vec d, G l (y - u) * cos (p ⬝ᵥ (y - u - x)) =
        cos (p ⬝ᵥ (y - x)) * (cos (p ⬝ᵥ u) * K u) +
          sin (p ⬝ᵥ (y - x)) * (sin (p ⬝ᵥ u) * K u) := by
      intro u
      have : p ⬝ᵥ (y - u - x) = p ⬝ᵥ (y - x) - p ⬝ᵥ u := by
        rw [sub_right_comm, dotProduct_sub]
      simp only [hG, hK, sub_sub_cancel, this, cos_sub]
      ring
    simp only [e2]
    rw [integral_add (hci.const_mul _) (hsi.const_mul _), integral_const_mul, integral_const_mul,
      hcos, hsin, mul_zero, add_zero]
  have hibp : ∀ p : Vec d, ∫ w, h w * sin (p ⬝ᵥ (w - x)) =
      -(cos (p ⬝ᵥ (y - x)) * ∑ l, p l * Kh l p) := by
    intro p
    have hsn : Continuous fun w : Vec d ↦ sin (p ⬝ᵥ (w - x)) := by unfold dotProduct; fun_prop
    have hcs : Continuous fun w : Vec d ↦ cos (p ⬝ᵥ (w - x)) := by unfold dotProduct; fun_prop
    have h1 : ∀ w : Vec d, HasFDerivAt (fun w : Vec d ↦ sin (p ⬝ᵥ (w - x)))
        (cos (p ⬝ᵥ (w - x)) • ∑ i, p i • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin d ↦ ℝ) i) w := by
      intro w
      have h2 : HasFDerivAt (fun w : Vec d ↦ p ⬝ᵥ (w - x))
          (∑ i, p i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) w := by
        refine ((ContinuousLinearMap.hasFDerivAt _).sub_const (p ⬝ᵥ x)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun v ↦ ?_)
        simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
      exact h2.sin
    have hfd : ∀ (l : Fin d) (w : Vec d),
        fderiv ℝ (fun w : Vec d ↦ sin (p ⬝ᵥ (w - x))) w (Pi.single l 1) =
          cos (p ⬝ᵥ (w - x)) * p l := by
      intro l w
      rw [(h1 w).fderiv]
      simp [Pi.single_apply]
    have hl : ∀ l, ∫ w, sin (p ⬝ᵥ (w - x)) * DG l w =
        -(p l * (cos (p ⬝ᵥ (y - x)) * Kh l p)) := by
      intro l
      have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Vec d)))
        (f := fun w : Vec d ↦ sin (p ⬝ᵥ (w - x))) (g := G l) (v := Pi.single l 1)
        (by
          simp only [hfd]
          exact ((hcs.mul_const _).mul (hGc l).continuous).integrable_of_hasCompactSupport
            (hGs l).mul_left)
        ((hsn.mul (hDGc l)).integrable_of_hasCompactSupport (hDGs l).mul_left)
        ((hsn.mul (hGc l).continuous).integrable_of_hasCompactSupport (hGs l).mul_left)
        (fun w _ ↦ (h1 w).differentiableAt) (fun w _ ↦ ((hGc l).differentiable one_ne_zero) w)
      change ∫ w, sin (p ⬝ᵥ (w - x)) * fderiv ℝ (G l) w (Pi.single l 1) = _
      rw [h3, ← htr l p, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      simp only [hfd]
      ring
    simp only [hh, Finset.sum_mul, mul_comm (DG _ _)]
    rw [integral_finsetSum _ fun l _ ↦ ((hsn.mul (hDGc l)).integrable_of_hasCompactSupport
      (hDGs l).mul_left : Integrable fun w ↦ sin (p ⬝ᵥ (w - x)) * DG l w)]
    simp only [hl, Finset.sum_neg_distrib, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by ring)
  -- Fubini in `(w, t)`
  set F : Vec d → ℝ → ℝ := fun w t ↦ π ^ ((d : ℝ) / 2) * ((w - x) k / 2) *
    t ^ (-(d : ℝ) / 2 - 1) * rexp (-((w - x) ⬝ᵥ (w - x)) / (4 * t)) * h w with hF
  have hae : ∀ᵐ w : Vec d, w ≠ x := by
    have : NeZero d := ⟨by omega⟩
    simp [ae_iff, measure_singleton]
  have hww : Continuous fun w : Vec d ↦ (w - x) ⬝ᵥ (w - x) := by unfold dotProduct; fun_prop
  have hFm : AEStronglyMeasurable (Function.uncurry F)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Measurable.aestronglyMeasurable ?_
    have h1 := hhc.measurable.comp (measurable_fst : Measurable (Prod.fst : Vec d × ℝ → Vec d))
    have h2 := hww.measurable.comp (measurable_fst : Measurable (Prod.fst : Vec d × ℝ → Vec d))
    simp only [Function.comp_def] at h1 h2
    change Measurable fun q : Vec d × ℝ ↦ F q.1 q.2
    simp only [hF]
    fun_prop
  have hNh : Integrable fun w ↦ sorepr_kernel k x w * h w := by
    simpa only [smul_eq_mul, mul_comm] using
      (sorepr_kernel_locallyIntegrable (by omega : 0 < d) k x).integrable_smul_left_of_hasCompactSupport
        hhc hhs
  have hinner : ∀ᵐ w : Vec d, ∫ t in Ioi (0 : ℝ), F w t =
      (2 * π) ^ d * (sorepr_kernel k x w * h w) := by
    filter_upwards [hae] with w hw
    simp only [hF]
    rw [integral_mul_const, (soloc_kernel_time hd k hw).2, mul_assoc]
  have hFi : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff hFm).2 ⟨?_, ?_⟩
    · filter_upwards [hae] with w hw
      change IntegrableOn (fun t ↦ F w t) (Ioi 0)
      simp only [hF]
      exact (soloc_kernel_time hd k hw).1.mul_const _
    · refine (hNh.norm.const_mul ((2 * π) ^ d)).congr ?_
      filter_upwards [hae] with w hw
      have e1 : EqOn (fun t ↦ ‖F w t‖) (fun t ↦ |π ^ ((d : ℝ) / 2) * ((w - x) k / 2) *
          t ^ (-(d : ℝ) / 2 - 1) * rexp (-((w - x) ⬝ᵥ (w - x)) / (4 * t))| * |h w|) (Ioi 0) := by
        intro t _
        simp only [hF, Real.norm_eq_abs, abs_mul]
      change _ = ∫ t in Ioi (0 : ℝ), ‖F w t‖
      rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_mul_const]
      have e2 : ∫ t in Ioi (0 : ℝ), |π ^ ((d : ℝ) / 2) * ((w - x) k / 2) *
          t ^ (-(d : ℝ) / 2 - 1) * rexp (-((w - x) ⬝ᵥ (w - x)) / (4 * t))| =
          |(2 * π) ^ d * sorepr_kernel k x w| := by
        have e3 : EqOn (fun t : ℝ ↦ |π ^ ((d : ℝ) / 2) * ((w - x) k / 2) *
            t ^ (-(d : ℝ) / 2 - 1) * rexp (-((w - x) ⬝ᵥ (w - x)) / (4 * t))|)
            (fun t ↦ |(w - x) k / 2| * (π ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2 - 1) *
              rexp (-((w - x) ⬝ᵥ (w - x)) / (4 * t)))) (Ioi 0) := by
          intro t (ht : 0 < t)
          simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos pi_pos _),
            abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos (Real.exp_pos _)]
          ring
        rw [← (soloc_kernel_time hd k hw).2, setIntegral_congr_fun measurableSet_Ioi e3,
          integral_const_mul]
        have e4 : ∫ t in Ioi (0 : ℝ), π ^ ((d : ℝ) / 2) * ((w - x) k / 2) *
            t ^ (-(d : ℝ) / 2 - 1) * rexp (-((w - x) ⬝ᵥ (w - x)) / (4 * t)) =
            (w - x) k / 2 * ∫ t in Ioi (0 : ℝ), π ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2 - 1) *
              rexp (-((w - x) ⬝ᵥ (w - x)) / (4 * t)) := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)
        rw [e4, abs_mul, abs_of_nonneg (a := ∫ t in Ioi (0 : ℝ), _)]
        refine setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        positivity
      rw [e2, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (show (0 : ℝ) < (2 * π) ^ d by positivity), mul_assoc]
  -- the inner integral at a fixed time
  have hdot0 : ∀ p : Vec d, 0 ≤ p ⬝ᵥ p := fun p ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  set m : Vec d → ℝ := fun p ↦ p k * ∑ l, p l * Kh l p with hm
  have hKhc : ∀ l, Continuous (Kh l) := fun l ↦ continuous_const.mul
    ((soloc_Khat_continuous hlaw hs a b l e).comp (continuous_const_smul _))
  have hKhi : ∀ l, Integrable (Kh l) := fun l ↦
    ((soloc_Khat_integrable hlaw hs hR a b l e).comp_smul hs0.ne').const_mul _
  have hmc : Continuous m :=
    (continuous_apply k).mul (continuous_finsetSum _ fun l _ ↦ (continuous_apply l).mul (hKhc l))
  have hpp : Continuous fun p : Vec d ↦ p ⬝ᵥ p := by unfold dotProduct; fun_prop
  have htime : ∀ t ∈ Ioi (0 : ℝ), ∫ w, F w t =
      -∫ p : Vec d, cos (p ⬝ᵥ (y - x)) * m p * rexp (-t * (p ⬝ᵥ p)) := by
    intro t (ht : 0 < t)
    set H : Vec d → Vec d → ℝ := fun w p ↦
      h w * (p k * rexp (-t * (p ⬝ᵥ p)) * sin (p ⬝ᵥ (w - x))) with hH
    have hgauss : Integrable fun p : Vec d ↦ |p k| * rexp (-t * (p ⬝ᵥ p)) := by
      have h1 : ∀ i : Fin d, Integrable fun q : ℝ ↦
          |q| ^ (if i = k then 1 else 0) * rexp (-t * q ^ 2) := by
        intro i
        have h := integrable_rpow_mul_exp_neg_mul_sq ht
          (s := (((if i = k then 1 else 0 : ℕ)) : ℝ))
          (by have := Nat.cast_nonneg (α := ℝ) (if i = k then 1 else 0); linarith)
        refine h.norm.congr (Filter.Eventually.of_forall fun q ↦ ?_)
        simp only [Real.rpow_natCast, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      refine (Integrable.fintype_prod h1).congr (Filter.Eventually.of_forall fun p ↦ ?_)
      have h3 : rexp (-t * (p ⬝ᵥ p)) = ∏ i, rexp (-t * p i ^ 2) := by
        rw [← Real.exp_sum, dotProduct, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
      simp only [Finset.prod_mul_distrib, h3, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
        Finset.mem_univ, ite_true]
    have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
      have hHc : Continuous fun q : Vec d × Vec d ↦ H q.1 q.2 := by
        have h1 : Continuous fun q : Vec d × Vec d ↦ q.2 ⬝ᵥ (q.1 - x) := by
          unfold dotProduct; fun_prop
        have h2 := hpp.comp (continuous_snd : Continuous (Prod.snd : Vec d × Vec d → Vec d))
        have h3 := hhc.comp (continuous_fst : Continuous (Prod.fst : Vec d × Vec d → Vec d))
        simp only [Function.comp_def] at h2 h3
        simp only [hH]
        fun_prop
      refine (hhi.norm.mul_prod hgauss).mono' hHc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ ?_)
      simp only [Function.uncurry, hH, norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))
        (abs_nonneg _)
    have e1 : ∀ w, F w t = ∫ p, H w p := by
      intro w
      have hG1 : Integrable fun p : Vec d ↦ (∏ r : Fin 1, (p k : ℂ)) *
          Complex.exp (Complex.I * (p ⬝ᵥ (w - x) : ℝ) - t * (p ⬝ᵥ p : ℝ)) := by
        refine hgauss.mono' (by
          have := (hdot (w - x))
          exact (by fun_prop : Continuous _).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p ↦ le_of_eq ?_)
        simp [Complex.norm_exp]
      have h2 : (soloc_G (fun _ : Fin 1 ↦ k) t (w - x)).im =
          ∫ p : Vec d, p k * rexp (-t * (p ⬝ᵥ p)) * sin (p ⬝ᵥ (w - x)) := by
        refine (integral_im hG1).symm.trans
          (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_))
        have e2 : Complex.I * (p ⬝ᵥ (w - x) : ℝ) - t * (p ⬝ᵥ p : ℝ) =
            ((-t * (p ⬝ᵥ p) : ℝ) : ℂ) + ((p ⬝ᵥ (w - x) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        simp only [Finset.univ_unique, Finset.prod_singleton, RCLike.im_to_complex, e2,
          Complex.im_ofReal_mul, Complex.exp_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
        ring
      rw [soloc_G_single k ht, Complex.I_mul_im, Complex.ofReal_re] at h2
      simp only [hF, hH]
      rw [integral_const_mul, ← h2, mul_comm]
    simp only [e1]
    rw [integral_integral_swap hHi, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    have e3 : ∀ w, H w p = p k * rexp (-t * (p ⬝ᵥ p)) * (h w * sin (p ⬝ᵥ (w - x))) :=
      fun w ↦ by simp only [hH]; ring
    simp only [e3]
    rw [integral_const_mul, hibp]
    simp only [hm]
    ring
  -- the time integral of the inner integral
  set E : Vec d → ℝ → ℝ := fun p t ↦ cos (p ⬝ᵥ (y - x)) * m p * rexp (-t * (p ⬝ᵥ p)) with hE
  have hexp : ∀ p : Vec d, p ≠ 0 → IntegrableOn (fun t : ℝ ↦ rexp (-t * (p ⬝ᵥ p))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), rexp (-t * (p ⬝ᵥ p)) = (p ⬝ᵥ p)⁻¹ := by
    intro p hp
    have hr : 0 < p ⬝ᵥ p := (hdot0 p).lt_of_ne' fun h ↦ hp (dotProduct_self_eq_zero.1 h)
    have e1 : (fun t : ℝ ↦ rexp (-t * (p ⬝ᵥ p))) = fun t ↦ rexp (-(p ⬝ᵥ p) * t) := by
      funext t; ring_nf
    rw [e1]
    refine ⟨integrableOn_exp_mul_Ioi (by linarith) 0, ?_⟩
    rw [integral_exp_mul_Ioi (by linarith), mul_zero, exp_zero, neg_div_neg_eq, one_div]
  have hpae : ∀ᵐ p : Vec d, p ≠ 0 := by
    have : NeZero d := ⟨by omega⟩
    simp [ae_iff, measure_singleton]
  set Q : Vec d → ℝ := fun p ↦ m p / (p ⬝ᵥ p) with hQ
  have hQle : ∀ p, |Q p| ≤ ∑ l, |Kh l p| := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · simp [hQ, hm, Finset.sum_nonneg]
    have hr : 0 < p ⬝ᵥ p := (hdot0 p).lt_of_ne' fun h ↦ hp (dotProduct_self_eq_zero.1 h)
    rw [hQ]
    simp only [abs_div, abs_of_pos hr]
    rw [div_le_iff₀ hr, hm]
    simp only []
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [← mul_assoc, abs_mul, mul_comm |Kh l p|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_mul, ← soloc_vecNorm_sq, sq]
    exact mul_le_mul (soloc_abs_le_vecNorm p k) (soloc_abs_le_vecNorm p l) (abs_nonneg _)
      ((norm_nonneg _).trans (sospec_norm_le_vecNorm p))
  have hQm : Measurable Q := hmc.measurable.div hpp.measurable
  have hQi : Integrable Q := (integrable_finsetSum _ fun l _ ↦ (hKhi l).abs).mono'
    hQm.aestronglyMeasurable (Filter.Eventually.of_forall hQle)
  have hEc : Continuous fun q : Vec d × ℝ ↦ E q.1 q.2 := by
    have h1 := (Real.continuous_cos.comp (hdot (y - x))).comp
      (continuous_fst : Continuous (Prod.fst : Vec d × ℝ → Vec d))
    have h2 := hmc.comp (continuous_fst : Continuous (Prod.fst : Vec d × ℝ → Vec d))
    have h3 := hpp.comp (continuous_fst : Continuous (Prod.fst : Vec d × ℝ → Vec d))
    simp only [Function.comp_def] at h1 h2 h3
    simp only [hE]
    fun_prop
  have hEn : ∀ (p : Vec d), ∀ t : ℝ, ‖E p t‖ ≤ |m p| * rexp (-t * (p ⬝ᵥ p)) := by
    intro p t
    simp only [hE, norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
      (exp_pos _).le
  have hEi : Integrable (Function.uncurry E) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff hEc.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hpae] with p hp
      exact ((hexp p hp).1.const_mul |m p|).mono'
        (hEc.comp (by fun_prop : Continuous fun t : ℝ ↦ (p, t))).aestronglyMeasurable
        (Filter.Eventually.of_forall (hEn p))
    · refine hQi.norm.mono' hEc.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [hpae] with p hp
      have hr : 0 ≤ p ⬝ᵥ p := hdot0 p
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hexp p hp).1.const_mul |m p|) (Filter.Eventually.of_forall (hEn p))).trans_eq ?_
      rw [integral_const_mul, (hexp p hp).2, hQ, Real.norm_eq_abs, abs_div, abs_of_nonneg hr,
        div_eq_mul_inv]
  have hEint : ∫ t in Ioi (0 : ℝ), ∫ p, E p t = ∫ p : Vec d, cos (p ⬝ᵥ (y - x)) * Q p := by
    rw [← integral_integral_swap hEi]
    refine integral_congr_ae ?_
    filter_upwards [hpae] with p hp
    simp only [hE]
    rw [integral_const_mul, (hexp p hp).2, hQ]
    ring
  have hJ : ∀ p : Vec d, soloc_Jhat μ₀ hd k e s p a b = -Q p := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · simp [soloc_Jhat, soloc_n, hQ, hm]
    have h1 := soloc_structure hlaw hs hR hd hs0 hp a b e
    have hr : 0 < p ⬝ᵥ p := (hdot0 p).lt_of_ne' fun h ↦ hp (dotProduct_self_eq_zero.1 h)
    have h2 : Q p = soloc_n p k * (s ^ d * ∑ l, soloc_n p l * sospecKhat μ₀ a b l e (s • p)) := by
      simp only [hQ, hm, hKh, soloc_n, ← soloc_vecNorm_sq]
      simp only [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h2, h1]
    simp only [soloc_Jhat, soloc_f]
    ring
  have hkey : ∫ w, ∫ t in Ioi (0 : ℝ), F w t =
      (2 * π) ^ d * ∫ w, sorepr_kernel k x w * h w := by
    rw [← integral_const_mul]
    exact integral_congr_ae hinner
  rw [integral_integral_swap hFi, setIntegral_congr_fun measurableSet_Ioi htime, integral_neg,
    hEint] at hkey
  change ∫ w, sorepr_kernel k x w * h w = _
  simp only [soloc_Jinf, Matrix.of_apply, hJ, mul_neg, integral_neg]
  have hfin : ∫ p : Vec d, cos (p ⬝ᵥ (y - x)) * Q p =
      -((2 * π) ^ d * ∫ w, sorepr_kernel k x w * h w) := by linarith
  rw [hfin, mul_neg, neg_neg, inv_mul_cancel_left₀ (by positivity)]

end IntermittentField
