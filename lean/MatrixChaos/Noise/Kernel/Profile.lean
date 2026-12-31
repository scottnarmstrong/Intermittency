module

public import MatrixChaos.Frozen.Defs.noiseH
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.kernelK
import MatrixChaos.Kernel.K2
import MatrixChaos.Separable.KernelEst.K2
import MatrixChaos.Separable.KernelEst.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The kernel `K_u(z) = K_u(z, 0)` of a (K2) kernel and the function `H`

Elementary facts behind Step 1 of the proof of Lemma 10.1 (`10-pf-noise.tex:21-25`), for a (K2)
kernel with `κ₀ = 1`: bounds on `K_u(z)`, its independence of `u` beyond the scale of `|z|`, the
identity `K_a(e^{-a} w) = a - ∫_0^a (1 - k₀(e^{-v} w)) dv`, and the convergence of that integral
to `H(w)`. -/

public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

theorem k2_le_one (h : SatisfiesK2 k₀ 1 φ) (z : EuclideanSpace ℝ (Fin d)) : k₀ z ≤ 1 := by
  obtain ⟨-, hφ, hc, -, -, hL2, hk⟩ := h
  have hmul : ∀ w, Integrable fun y => φ y * φ (y - w) := fun w =>
    (hφ.continuous.mul (hφ.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      hc.mul_right
  have hsq : Integrable fun y => φ y * φ y := by simpa using hmul 0
  have hsq' : Integrable fun y => φ (y - z) * φ (y - z) := hsq.comp_sub_right z
  have hI : ∫ y, φ y * φ y = 1 := by simpa only [sq] using hL2
  have hle : ∫ y, φ y * φ (y - z) ≤ ∫ y, (φ y * φ y + φ (y - z) * φ (y - z)) / 2 :=
    integral_mono (hmul z) ((hsq.add hsq').div_const 2) fun y => by
      nlinarith [sq_nonneg (φ y - φ (y - z))]
  rw [integral_div, integral_add hsq hsq',
    integral_sub_right_eq_self (fun y => φ y * φ y) z, hI] at hle
  rw [hk, one_mul]
  linarith

/-! ## The kernel -/

theorem continuous_kernelK_zero (h : SatisfiesK2 k₀ 1 φ) :
    Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => kernelK k₀ p.1 p.2 0 :=
  (Separable.continuous_kernelK (Separable.contDiff_of_satisfiesK2 h).continuous).comp
    (f := fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => (p.1, p.2, 0)) (by fun_prop)

/-- `K_a(e^{-a} w) = a - ∫_0^a (1 - k₀(e^{-v} w)) dv`. -/
theorem kernelK_exp_neg_smul (h : SatisfiesK2 k₀ 1 φ) (a : ℝ≥0) (w : EuclideanSpace ℝ (Fin d)) :
    kernelK k₀ a (Real.exp (-a) • w) 0
      = a - ∫ v in (0 : ℝ)..a, (1 - k₀ (Real.exp (-v) • w)) := by
  have hk := (Separable.contDiff_of_satisfiesK2 h).continuous
  have hint : IntervalIntegrable (fun v => k₀ (Real.exp (-v) • w)) volume 0 a :=
    (hk.comp (by fun_prop)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, sub_sub_cancel,
    kernelK]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := a)
    (fun v => k₀ (Real.exp (-v) • w)) a
  rw [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [smul_smul, ← Real.exp_add]
  congr 3
  ring

/-! ## The function `H` -/

private theorem abs_noiseH_integrand_sub_le {L : ℝ}
    (hlip : ∀ z w, |k₀ z - k₀ w| ≤ L * ‖z - w‖) {u : ℝ} (hu : 0 < u)
    (w w' : EuclideanSpace ℝ (Fin d)) :
    ‖(1 - k₀ (u • w)) / u - (1 - k₀ (u • w')) / u‖ ≤ L * ‖w - w'‖ := by
  rw [← sub_div, sub_sub_sub_cancel_left, Real.norm_eq_abs, abs_div, abs_of_pos hu,
    div_le_iff₀ hu]
  refine (hlip _ _).trans_eq ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hu.le, norm_sub_rev]
  ring

private theorem intervalIntegrable_noiseH (h : SatisfiesK2 k₀ 1 φ)
    (w : EuclideanSpace ℝ (Fin d)) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun u => (1 - k₀ (u • w)) / u) volume 0 b := by
  have hk := (Separable.contDiff_of_satisfiesK2 h).continuous
  obtain ⟨L, -, hlip⟩ := Kernel.k2_exists_abs_sub_le h
  refine (intervalIntegrable_const (c := L * ‖w‖)).mono_fun'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [uIoc_of_le hb]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  simpa [Kernel.k2_apply_zero h] using abs_noiseH_integrand_sub_le hlip hu.1 w 0

theorem continuous_noiseH (h : SatisfiesK2 k₀ 1 φ) : Continuous (noiseH k₀) := by
  obtain ⟨L, hL, hlip⟩ := Kernel.k2_exists_abs_sub_le h
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun w w' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, noiseH, noiseH,
    ← intervalIntegral.integral_sub (intervalIntegrable_noiseH h w zero_le_one)
      (intervalIntegrable_noiseH h w' zero_le_one), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * ‖w - w'‖)
    fun u hu => ?_).trans_eq (by rw [sub_zero, abs_one, mul_one]; rfl)
  rw [uIoc_of_le zero_le_one] at hu
  exact abs_noiseH_integrand_sub_le hlip hu.1 w w'

/-- `∫_0^a (1 - k₀(e^{-v} w)) dv → H(w)` as `a → ∞`. -/
theorem tendsto_integral_noiseH (h : SatisfiesK2 k₀ 1 φ) (w : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun a : ℝ => ∫ v in (0 : ℝ)..a, (1 - k₀ (Real.exp (-v) • w))) atTop
      (𝓝 (noiseH k₀ w)) := by
  have hk := (Separable.contDiff_of_satisfiesK2 h).continuous
  have hsubst : ∀ a : ℝ, 0 ≤ a → ∫ v in (0 : ℝ)..a, (1 - k₀ (Real.exp (-v) • w))
      = noiseH k₀ w - ∫ u in (0 : ℝ)..Real.exp (-a), (1 - k₀ (u • w)) / u := by
    intro a ha
    have he : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hcv := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := a)
      (f := fun v => Real.exp (-v)) (f' := fun v => -Real.exp (-v))
      (g := fun u => (1 - k₀ (u • w)) / u) (by fun_prop)
      (fun v _ => by simpa using ((hasDerivAt_neg v).exp).hasDerivWithinAt) (by fun_prop)
      (ContinuousOn.div (Continuous.continuousOn (by fun_prop)) continuousOn_id
        (by rintro u ⟨v, -, rfl⟩; exact (Real.exp_pos _).ne'))
    have hpt : ∀ v : ℝ, ((fun u => (1 - k₀ (u • w)) / u) ∘ fun v => Real.exp (-v)) v
        * -Real.exp (-v) = -(1 - k₀ (Real.exp (-v) • w)) := fun v => by
      simp only [Function.comp_apply]
      field_simp
    simp only [hpt, intervalIntegral.integral_neg, neg_zero, Real.exp_zero] at hcv
    have hI := intervalIntegrable_noiseH h w (Real.exp_pos (-a)).le
    have hadd := intervalIntegral.integral_add_adjacent_intervals hI
      (hI.symm.trans (intervalIntegrable_noiseH h w zero_le_one))
    rw [intervalIntegral.integral_symm (Real.exp (-a)) 1] at hcv
    rw [noiseH]
    linarith
  have hzero : Tendsto (fun a : ℝ => ∫ u in (0 : ℝ)..Real.exp (-a), (1 - k₀ (u • w)) / u)
      atTop (𝓝 0) := by
    obtain ⟨L, -, hlip⟩ := Kernel.k2_exists_abs_sub_le h
    refine squeeze_zero_norm (a := fun a => L * ‖w‖ * Real.exp (-a)) (fun a => ?_)
      (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (L * ‖w‖))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * ‖w‖)
      fun u hu => ?_).trans_eq (by rw [sub_zero, abs_of_pos (Real.exp_pos _)])
    rw [uIoc_of_le (Real.exp_pos _).le] at hu
    simpa [Kernel.k2_apply_zero h] using abs_noiseH_integrand_sub_le hlip hu.1 w 0
  have hlim := hzero.const_sub (noiseH k₀ w)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha using (hsubst a ha).symm

end MatrixChaos.Noise
