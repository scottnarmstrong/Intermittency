module

public import SpontaneousStochasticity.Current.Mollification
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The derivative bound for rescaled smooth current tests -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Section4.Provider.Homogenization Algsuperdiff.Section4.Support
open ContinuousLinearMap Homogenization MeasureTheory
open scoped Convolution

variable {d : ℕ}

private theorem current_bump_rescale {eps : ℝ} (heps : 0 < eps) (x : Vec d) :
    current_bump eps x = current_bump 1 (eps⁻¹ • x) := by
  rw [ContDiffBump.apply, ContDiffBump.apply]
  simp only [current_bump, dite_eq_left heps, dite_eq_left (show (0 : ℝ) < 1 by norm_num),
    sub_zero, smul_smul]
  have hdiv : eps / (eps / 2) = 1 / (1 / 2 : ℝ) := by field_simp
  have hinv : (eps / 2)⁻¹ = (1 / 2 : ℝ)⁻¹ * eps⁻¹ := by
    rw [div_eq_mul_inv, mul_inv_rev, inv_inv]
    norm_num
  rw [hdiv, hinv]

private theorem current_normed_bump_rescale {eps : ℝ} (heps : 0 < eps) (x : Vec d) :
    (current_bump eps).normed volume x =
      (eps ^ Module.finrank ℝ (Vec d))⁻¹ * (current_bump 1).normed volume (eps⁻¹ • x) := by
  have hm := Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
    (fun z : Vec d => current_bump 1 z) heps.le
  simp only [smul_eq_mul] at hm
  simp_rw [← current_bump_rescale heps] at hm
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, current_bump_rescale heps, hm]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem current_normed_bump_deriv_rescale {eps : ℝ} (heps : 0 < eps) (x v : Vec d) :
    fderiv ℝ ((current_bump eps).normed volume) x v =
      (eps ^ Module.finrank ℝ (Vec d))⁻¹ *
        eps⁻¹ * fderiv ℝ ((current_bump 1).normed volume) (eps⁻¹ • x) v := by
  let scale : Vec d →L[ℝ] Vec d := eps⁻¹ • ContinuousLinearMap.id ℝ (Vec d)
  let f := (current_bump (d := d) 1).normed volume
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (current_bump 1).contDiff_normed
  have hdiff : HasFDerivAt f (fderiv ℝ f (scale x)) (scale x) :=
    (hf.differentiable (by simp) (scale x)).hasFDerivAt
  have hs := (hdiff.comp x scale.hasFDerivAt).const_mul
    (eps ^ Module.finrank ℝ (Vec d))⁻¹
  have he : (fun y => (eps ^ Module.finrank ℝ (Vec d))⁻¹ * f (scale y)) =
      (current_bump eps).normed volume := funext fun y => (current_normed_bump_rescale heps y).symm
  simp only [Function.comp_def] at hs
  rw [he] at hs
  rw [hs.fderiv]
  change (eps ^ Module.finrank ℝ (Vec d))⁻¹ * fderiv ℝ f (eps⁻¹ • x) (eps⁻¹ • v) = _
  rw [map_smul, smul_eq_mul, mul_assoc]

private theorem current_normed_bump_deriv_L1 {eps : ℝ} (heps : 0 < eps) (v : Vec d) :
    (∫ y, |fderiv ℝ ((current_bump eps).normed (volume : Measure (Vec d))) y v|) =
      eps⁻¹ * ∫ y, |fderiv ℝ ((current_bump 1).normed volume) y v| := by
  have he (y : Vec d) :
      |fderiv ℝ ((current_bump eps).normed (volume : Measure (Vec d))) y v| =
        ((eps ^ Module.finrank ℝ (Vec d))⁻¹ * eps⁻¹) *
          |fderiv ℝ ((current_bump 1).normed volume) (eps⁻¹ • y) v| := by
    rw [current_normed_bump_deriv_rescale heps, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (eps ^ Module.finrank ℝ (Vec d))⁻¹ * eps⁻¹)]
  simp_rw [he, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
    (fun y : Vec d => |fderiv ℝ ((current_bump 1).normed volume) y v|) heps.le, smul_eq_mul]
  field_simp

/-- Smoothing a Hölder field at the canonical radius gives the derivative
bound with exponent `alpha - 1`. -/
theorem current_exists_convolutionVec_deriv_bound (v : Vec d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Vec d → Vec d}, Continuous G →
      ∀ {alpha K : ℝ}, 0 ≤ alpha → 0 ≤ K → HolderSeminormBoundOn Set.univ alpha K G →
      ∀ eps > 0, ∀ (x : Vec d) (i : Fin d),
        |fderiv ℝ (fun y => convolutionVec ((current_bump eps).normed volume) G y i) x v| ≤
          C * K * eps ^ (alpha - 1) := by
  let C := ∫ y, |fderiv ℝ ((current_bump 1).normed (volume : Measure (Vec d))) y v|
  have hC : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  refine ⟨C, hC, ?_⟩
  intro G hG alpha K hα hK hHolder eps heps x i
  let bump := (current_bump (d := d) eps).normed volume
  let deriv (z : Vec d) := fderiv ℝ bump z v
  have hbc : HasCompactSupport bump := (current_bump eps).hasCompactSupport_normed
  have hbs : ContDiff ℝ (⊤ : ℕ∞) bump := (current_bump eps).contDiff_normed
  have hdcont : Continuous deriv := (hbs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdcompact : HasCompactSupport deriv := hbc.fderiv_apply (𝕜 := ℝ) v
  have hdint : Integrable deriv volume := hdcont.integrable_of_hasCompactSupport hdcompact
  have hd0 : ∫ y, deriv y = 0 := by
    have hz (y : Vec d) : fderiv ℝ (fun _ : Vec d => (1 : ℝ)) y v = 0 := by
      exact (congrArg (fun A : Vec d →L[ℝ] ℝ => A v) ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) y).fderiv))
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : Vec d => (1 : ℝ)) (g := bump) (v := v)
      (by simp only [hz, zero_mul]; exact MeasureTheory.integrable_zero (ε' := ℝ) (μ := (volume : Measure (Vec d))))
      (by simpa only [one_mul] using hdint)
      (by simpa only [one_mul] using hbs.continuous.integrable_of_hasCompactSupport hbc)
      (fun _ _ => differentiableAt_const _)
      (fun z _ => hbs.differentiable (by simp) z)
    simpa only [one_mul, hz, zero_mul, integral_zero, neg_zero] using h
  let f (z : Vec d) := G z i
  have hf : Continuous f := (continuous_apply i).comp hG
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hs := hbc.hasFDerivAt_convolution_right (μ := volume) L hf.locallyIntegrable
    (hbs.of_le (by norm_num)) x
  have hs' : fderiv ℝ (fun y => convolutionVec bump G y i) x v =
      ∫ y, f y * deriv (x - y) := by
    change fderiv ℝ (f ⋆[L, volume] bump) x v = _
    rw [hs.fderiv]
    change (∫ y, (L.precompR (Vec d)) (f y) (fderiv ℝ bump (x - y))) v = _
    have hint : Integrable (fun y => (L.precompR (Vec d)) (f y) (fderiv ℝ bump (x - y))) volume := by
      exact (hbc.fderiv ℝ).convolutionExists_right (L.precompR (Vec d)) hf.locallyIntegrable
        (hbs.continuous_fderiv (by simp)) x
    rw [ContinuousLinearMap.integral_apply hint]
    rfl
  have hswap : (∫ y, f y * deriv (x - y)) = ∫ y, f (x - y) * deriv y := by
    exact (integral_sub_left_eq_self (fun y => f y * deriv (x - y)) volume x).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun y => by
        change f (x - y) * deriv (x - (x - y)) = _
        rw [sub_sub_cancel]))
  have hI : Integrable (fun y => f (x - y) * deriv y) volume :=
    ((hf.comp (continuous_const.sub continuous_id)).mul hdcont).integrable_of_hasCompactSupport
      hdcompact.mul_left
  have hconstant : ∫ y, f x * deriv y = 0 := by rw [integral_const_mul, hd0, mul_zero]
  have hcancel : (∫ y, f (x - y) * deriv y) = ∫ y, (f (x - y) - f x) * deriv y := by
    simp_rw [sub_mul]
    rw [integral_sub hI (hdint.const_mul _), hconstant, sub_zero]
  have hlinear : ∀ y, |(f (x - y) - f x) * deriv y| ≤ K * eps ^ alpha * |deriv y| := by
    intro y
    by_cases hz : deriv y = 0
    · simp [hz]
    have hsupp : tsupport deriv ⊆ tsupport bump :=
      (tsupport_fderiv_apply_subset ℝ v)
    have hy : ‖y‖ ≤ eps := by
      have hh := hsupp (subset_closure hz)
      rw [(current_bump eps).tsupport_normed_eq, current_bump_rOut heps] at hh
      exact mem_closedBall_zero_iff.mp hh
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h := norm_le_pi_norm (G (x - y) - G x) i
    refine h.trans ((hHolder (x - y) (Set.mem_univ _) x (Set.mem_univ _)).trans ?_)
    rw [sub_sub_cancel_left, norm_neg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hy hα) hK
  rw [hs', hswap, hcancel]
  calc
    _ ≤ ∫ y, |(f (x - y) - f x) * deriv y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, K * eps ^ alpha * |deriv y| :=
      integral_mono (by
        have h : Integrable (fun y => |f (x - y) * deriv y - f x * deriv y|) volume :=
          (hI.sub (hdint.const_mul (f x))).abs
        simpa only [sub_mul] using h)
        (hdint.abs.const_mul _) hlinear
    _ = _ := by
      rw [integral_const_mul]
      change K * eps ^ alpha * (∫ y, |fderiv ℝ ((current_bump eps).normed volume) y v|) = _
      rw [current_normed_bump_deriv_L1 heps, ← Real.rpow_neg_one]
      change K * eps ^ alpha * (eps ^ (-1 : ℝ) * C) = _
      calc
        _ = (C * K) * (eps ^ alpha * eps ^ (-1 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add heps, sub_eq_add_neg]

end SpontaneousStochasticity.Current
