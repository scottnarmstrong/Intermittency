module

public import LagrangianIntermittency.Decay.Fourier.Transform
public import SpontaneousStochasticity.Brown.Clock
import LagrangianIntermittency.Invariance.Fixed.Brownian
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The Gamma clock in the time transform (Proposition 4.8, Step 5)

`sections/12-decay.tex:72`. Let `J` be the sum of `N` exponential clocks of rate `N`, of mean one.
Replacing `a(r)` by `𝔼 a(rJ)` in `I_ϑ = ∫ e^{−iϑr} χ₀(r) a(r) dr` costs at most
`C (1 + |ϑ|) N^{−1/2} sup |a|` (`lldec3_clock_bound`), by the change of variables `v = rJ`.
The clock sum of rate `λ` scales with time (`lldec3_clock_map`).
-/

public section

open MeasureTheory SpontaneousStochasticity Brown
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Decay

/-- One exponential clock scaled by `c > 0` is the clock of rate `rate / c`. -/
private theorem lldec3_clock_one_map (rate rate' : Set.Ioi (0 : ℝ)) {c : ℝ≥0} (hc : 0 < c)
    (h : (rate' : ℝ) = rate.1 / c) :
    (exponentialClock rate).map (fun s ↦ c * s) = exponentialClock rate' := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hg' : Measurable fun s : ℝ≥0 ↦ g (c * s) := hg.comp (measurable_const_mul c)
  rw [lintegral_map hg (measurable_const_mul c), lintegral_exponentialClock rate hg',
    lintegral_exponentialClock rate' hg]
  set F : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (Real.exp (-(rate' : ℝ) * t)) * g (Real.toNNReal t) with hF
  have hFm : Measurable F := by fun_prop
  have hpre : (fun u : ℝ ↦ (c : ℝ) * u) ⁻¹' Set.Ioi 0 = Set.Ioi 0 := by
    ext u
    simp [mul_pos_iff_of_pos_left hc']
  have hcv : ∫⁻ t in Set.Ioi (0 : ℝ), F t =
      ENNReal.ofReal c * ∫⁻ u in Set.Ioi (0 : ℝ), F ((c : ℝ) * u) := by
    conv_lhs => rw [← Real.smul_map_volume_mul_left hc'.ne']
    rw [Measure.restrict_smul, lintegral_smul_measure, abs_of_pos hc', smul_eq_mul,
      setLIntegral_map measurableSet_Ioi hFm (measurable_const_mul _), hpre]
  have e : ∫⁻ u in Set.Ioi (0 : ℝ), F ((c : ℝ) * u) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rate.1 * u)) *
        g (c * Real.toNNReal u) := by
    refine lintegral_congr fun u ↦ ?_
    simp only [hF]
    rw [Real.toNNReal_mul hc'.le, Real.toNNReal_coe, h]
    congr 3
    field_simp
  rw [hcv, e, ← mul_assoc, ← ENNReal.ofReal_mul rate'.2.le, h, div_mul_cancel₀ _ hc'.ne']

/-- **Scaling of the Gamma clock**: the sum of `k` clocks of rate `rate`, multiplied by `c > 0`, is
the sum of `k` clocks of rate `rate / c`. -/
theorem lldec3_clock_map (rate rate' : Set.Ioi (0 : ℝ)) {c : ℝ≥0} (hc : 0 < c)
    (h : (rate' : ℝ) = rate.1 / c) (k : ℕ) :
    (exponentialClockSum rate k).map (fun s ↦ c * s) = exponentialClockSum rate' k := by
  induction k with
  | zero =>
    rw [exponentialClockSum, exponentialClockSum, Measure.map_dirac' (measurable_const_mul c),
      mul_zero]
  | succ k ih =>
    have := exponentialClockSum_isProbabilityMeasure rate k
    have := exponentialClock_isProbabilityMeasure rate
    have hadd : Measurable fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2 := measurable_fst.add measurable_snd
    have hm : Measurable fun s : ℝ≥0 ↦ c * s := measurable_const_mul c
    rw [exponentialClockSum, exponentialClockSum, ← ih, ← lldec3_clock_one_map rate rate' hc h,
      Measure.map_prod_map _ _ hm hm, Measure.map_map hm hadd,
      Measure.map_map hadd (hm.prodMap hm)]
    exact congrArg (fun f ↦ Measure.map f _) (funext fun p ↦ mul_add _ _ _)

/-- The weight `χ_ϑ(r) = e^{−iϑr} χ₀(r)`. -/
private noncomputable def lldec3_weight (χ₀ : ℝ → ℝ) (ϑ r : ℝ) : ℂ :=
  Complex.exp (-(ϑ * r : ℝ) * Complex.I) * (χ₀ r : ℂ)

private theorem lldec3_norm_weight (χ₀ : ℝ → ℝ) (ϑ r : ℝ) : ‖lldec3_weight χ₀ ϑ r‖ = |χ₀ r| := by
  rw [lldec3_weight, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- `∫ |χ_ϑ(v) − J⁻¹ χ_ϑ(v/J)| dv ≤ (8 L + 9)(1 + |ϑ|) |J − 1|` for `J > 0`. -/
private theorem lldec3_weight_diff {χ₀ : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1) (ϑ : ℝ) {J : ℝ}
    (hJ : 0 < J) :
    ∫ v, ‖lldec3_weight χ₀ ϑ v - (J⁻¹ : ℝ) * lldec3_weight χ₀ ϑ (v / J)‖ ≤
      (8 * L + 9) * (1 + |ϑ|) * |J - 1| := by
  have hχc : Continuous χ₀ := hL.continuous
  set w := lldec3_weight χ₀ ϑ with hw
  have hwc : Continuous w := by unfold w lldec3_weight; fun_prop
  have hzero (r : ℝ) (hr : r ∉ Set.Icc (1 / 8 : ℝ) (7 / 8)) : χ₀ r = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hr (h0 h)
  have hwcs : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 8 : ℝ))
      (b := 7 / 8)) fun r hr ↦ ?_
    by_contra h
    exact hr (by simp [hw, lldec3_weight, hzero r h])
  have hwi : Integrable w := hwc.integrable_of_hasCompactSupport hwcs
  have hwJ : Integrable (fun v ↦ w (v / J)) := hwi.comp_div hJ.ne'
  have hI : ∫ v, ‖w v‖ ≤ 1 := by
    have hz : ∀ r ∉ Set.Icc (1 / 8 : ℝ) (7 / 8), ‖w r‖ = 0 := fun r hr ↦ by
      rw [hw, lldec3_norm_weight, hzero r hr, abs_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (setIntegral_mono_on hwi.norm.integrableOn (integrableOn_const measure_Icc_lt_top.ne)
      measurableSet_Icc fun r _ ↦ show ‖w r‖ ≤ 1 by rw [hw, lldec3_norm_weight]; exact h1 r).trans
      ?_
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
    norm_num
  have hIJ : ∫ v, ‖w (v / J)‖ = J * ∫ v, ‖w v‖ := by
    rw [Measure.integral_comp_div (fun v ↦ ‖w v‖) J, abs_of_pos hJ, smul_eq_mul]
  have hsm (v : ℝ) : ‖((J⁻¹ : ℝ) : ℂ) * w (v / J)‖ = J⁻¹ * ‖w (v / J)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hJ.le)]
  have hI0 : 0 ≤ ∫ v, ‖w v‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hdiff : Integrable (fun v ↦ ‖w v - ((J⁻¹ : ℝ) : ℂ) * w (v / J)‖) :=
    (hwi.sub (hwJ.const_mul _)).norm
  have habs : 0 ≤ |ϑ| := abs_nonneg _
  have hJ1 : 0 ≤ |J - 1| := abs_nonneg _
  by_cases hfar : 1 / 2 ≤ |J - 1|
  · have h2 : ∫ v, ‖w v - ((J⁻¹ : ℝ) : ℂ) * w (v / J)‖ ≤ 2 := by
      refine (integral_mono hdiff (hwi.norm.add (hwJ.norm.const_mul J⁻¹)) fun v ↦
        (norm_sub_le _ _).trans_eq (by rw [hsm]; rfl)).trans ?_
      rw [integral_add' hwi.norm (hwJ.norm.const_mul J⁻¹), integral_const_mul, hIJ, ← mul_assoc,
        inv_mul_cancel₀ hJ.ne', one_mul]
      linarith
    have h3 : (4 : ℝ) ≤ (8 * L + 9) * (1 + |ϑ|) := by nlinarith
    exact h2.trans (le_trans (by linarith) (mul_le_mul_of_nonneg_right h3 hJ1))
  · rw [not_le] at hfar
    have hJhalf : 1 / 2 < J := by linarith [(abs_lt.1 hfar).1]
    have hJtwo : J < 3 / 2 := by linarith [(abs_lt.1 hfar).2]
    have hlip (a b : ℝ) : ‖w a - w b‖ ≤ (L + |ϑ|) * |a - b| := by
      have e : w a - w b = Complex.exp (-(ϑ * a : ℝ) * Complex.I) * ((χ₀ a - χ₀ b : ℝ) : ℂ) +
          (Complex.exp (-(ϑ * a : ℝ) * Complex.I) - Complex.exp (-(ϑ * b : ℝ) * Complex.I)) *
            (χ₀ b : ℂ) := by
        simp only [hw, lldec3_weight, Complex.ofReal_sub]
        ring
      have he : ‖Complex.exp (-(ϑ * a : ℝ) * Complex.I) - Complex.exp (-(ϑ * b : ℝ) * Complex.I)‖ ≤
          |ϑ| * |a - b| := by
        have e2 : Complex.exp (-(ϑ * a : ℝ) * Complex.I) - Complex.exp (-(ϑ * b : ℝ) * Complex.I) =
            Complex.exp (-(ϑ * b : ℝ) * Complex.I) *
              (Complex.exp (Complex.I * ((ϑ * b - ϑ * a : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [e2, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
        refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_sub_comm]
      rw [e, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, ← Real.dist_eq, ← dist_eq_norm]
        exact hL.dist_le_mul a b
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (norm_nonneg _) (h1 b)).trans he
    set S := Set.Icc (0 : ℝ) 2 with hS
    have hpt (v : ℝ) : ‖w v - w (v / J)‖ ≤
        S.indicator (fun _ ↦ (L + |ϑ|) * (4 * |J - 1|)) v := by
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv]
        refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ (add_nonneg hL0 habs))
        have e : v - v / J = v * (J - 1) / J := by field_simp
        rw [e, abs_div, abs_mul, abs_of_nonneg hv.1, abs_of_pos hJ, div_le_iff₀ hJ]
        nlinarith [hv.2]
      · rw [Set.indicator_of_notMem hv]
        have h1' : χ₀ v = 0 := hzero v fun h ↦ hv ⟨by linarith [h.1], by linarith [h.2]⟩
        have h2' : χ₀ (v / J) = 0 := by
          refine hzero _ fun h ↦ hv ?_
          rw [Set.mem_Icc, le_div_iff₀ hJ, div_le_iff₀ hJ] at h
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [hw, lldec3_weight, h1', h2']
    have hind : Integrable (S.indicator fun _ ↦ (L + |ϑ|) * (4 * |J - 1|)) :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    have hA : ∫ v, ‖w v - w (v / J)‖ ≤ 8 * (L + |ϑ|) * |J - 1| := by
      refine (integral_mono (hwi.sub hwJ).norm hind hpt).trans_eq ?_
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num),
        smul_eq_mul]
      ring
    have hB : |1 - J⁻¹| * ∫ v, ‖w (v / J)‖ ≤ |J - 1| := by
      have e : |1 - J⁻¹| = |J - 1| / J := by
        rw [show 1 - J⁻¹ = (J - 1) / J by field_simp, abs_div, abs_of_pos hJ]
      rw [e, hIJ, ← mul_assoc, div_mul_cancel₀ _ hJ.ne']
      exact mul_le_of_le_one_right hJ1 hI
    have hsum : Integrable (fun v ↦ ‖w v - w (v / J)‖ + |1 - J⁻¹| * ‖w (v / J)‖) :=
      (hwi.sub hwJ).norm.add (hwJ.norm.const_mul _)
    have h2 : ∫ v, ‖w v - ((J⁻¹ : ℝ) : ℂ) * w (v / J)‖ ≤ 8 * (L + |ϑ|) * |J - 1| + |J - 1| := by
      refine (integral_mono hdiff hsum fun v ↦ ?_).trans ?_
      · have e : w v - ((J⁻¹ : ℝ) : ℂ) * w (v / J) =
            (w v - w (v / J)) + ((1 - J⁻¹ : ℝ) : ℂ) * w (v / J) := by
          push_cast
          ring
        change ‖w v - ((J⁻¹ : ℝ) : ℂ) * w (v / J)‖ ≤ _
        rw [e]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      · rw [integral_add (f := fun v ↦ ‖w v - w (v / J)‖) (g := fun v ↦ |1 - J⁻¹| * ‖w (v / J)‖)
          (hwi.sub hwJ).norm (hwJ.norm.const_mul _), integral_const_mul]
        exact add_le_add hA hB
    refine h2.trans ?_
    have h3 : 8 * (L + |ϑ|) + 1 ≤ (8 * L + 9) * (1 + |ϑ|) := by nlinarith
    calc 8 * (L + |ϑ|) * |J - 1| + |J - 1| = (8 * (L + |ϑ|) + 1) * |J - 1| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hJ1

/-- **The clock replaces the time** (12:72). Let `J` be the sum of `N ≥ 1` exponential clocks of
rate `N`. If `|a| ≤ B` and `|𝔼 a(rJ)| ≤ b` for `r ∈ [1/8, 7/8]`, then `|∫ e^{−iϑr} χ₀(r) a(r) dr| ≤
b + B (8 L + 9)(1 + |ϑ|) / √N`, where `L` is a Lipschitz constant of `χ₀`. -/
theorem lldec3_clock_bound {χ₀ : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1) {a : ℝ → ℝ}
    (ha : Measurable a) {B : ℝ} (hB : ∀ r, |a r| ≤ B) {N : ℕ} (hN : 1 ≤ N)
    (rate : Set.Ioi (0 : ℝ)) (hrate : (rate : ℝ) = N) {b : ℝ}
    (hb : ∀ r ∈ Set.Icc (1 / 8 : ℝ) (7 / 8),
      |∫ s : ℝ≥0, a (r * s) ∂exponentialClockSum rate N| ≤ b) (ϑ : ℝ) :
    ‖lldec1b_hat (fun r ↦ χ₀ r * a r) ϑ‖ ≤ b + B * ((8 * L + 9) * (1 + |ϑ|)) / Real.sqrt N := by
  set μ := exponentialClockSum rate N with hμ
  have : IsProbabilityMeasure μ := exponentialClockSum_isProbabilityMeasure rate N
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hχc : Continuous χ₀ := hL.continuous
  set I := Set.Icc (1 / 8 : ℝ) (7 / 8) with hI
  set w := lldec3_weight χ₀ ϑ with hw
  have hwc : Continuous w := by unfold w lldec3_weight; fun_prop
  have hzero (r : ℝ) (hr : r ∉ I) : χ₀ r = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hr (h0 h)
  have hwz (r : ℝ) (hr : r ∉ I) : w r = 0 := by simp [hw, lldec3_weight, hzero r hr]
  have hwcs : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 8 : ℝ))
      (b := 7 / 8)) fun r hr ↦ ?_
    by_contra h
    exact hr (hwz r h)
  have hwi : Integrable w := hwc.integrable_of_hasCompactSupport hwcs
  have ham : Measurable fun r ↦ (a r : ℂ) := Complex.measurable_ofReal.comp ha
  have hab (r : ℝ) : ‖(a r : ℂ)‖ ≤ B := by rw [Complex.norm_real]; exact hB r
  have hwa {u : ℝ → ℝ} (hu : Integrable (fun r ↦ w r)) (f : ℝ → ℝ) (hf : Measurable f) :
      Integrable (fun r ↦ w r * (a (f r) : ℂ)) :=
    hu.mul_bdd (c := B) (ham.comp hf).aestronglyMeasurable (ae_of_all _ fun r ↦ hab _)
  have hprod : Integrable (fun p : ℝ × ℝ≥0 ↦ w p.1 * (a (p.1 * p.2) : ℂ)) (volume.prod μ) :=
    (hwi.comp_fst μ).mul_bdd (c := B) (ham.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hab _)
  set A : ℝ → ℝ := fun r ↦ ∫ s : ℝ≥0, a (r * s) ∂μ with hA
  have hAm : Measurable A :=
    (ha.comp (measurable_fst.mul (measurable_coe_nnreal_real.comp measurable_snd))
      |>.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hAb (r : ℝ) : |A r| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ fun s ↦ ?_)).trans (by simp)
    exact hB _
  have hhat (f : ℝ → ℝ) : lldec1b_hat (fun r ↦ χ₀ r * f r) ϑ = ∫ r, w r * (f r : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    simp only [hw, lldec3_weight, Complex.ofReal_mul]
    ring
  -- the clock average has size at most `b`
  have h2 : ‖∫ r, w r * (A r : ℂ)‖ ≤ b := by
    have hz : ∀ r ∉ I, w r * (A r : ℂ) = 0 := fun r hr ↦ by rw [hwz r hr, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (norm_setIntegral_le_of_norm_le_const (C := b) (s := I) measure_Icc_lt_top
      fun r hr ↦ ?_).trans ?_
    · rw [norm_mul, hw, lldec3_norm_weight, Complex.norm_real, Real.norm_eq_abs, ← one_mul b]
      exact mul_le_mul (h1 r) (hb r hr) (abs_nonneg _) zero_le_one
    · rw [hI, Real.volume_real_Icc_of_le (by norm_num)]
      exact mul_le_of_le_one_right hb0 (by norm_num)
  -- the change of variables for a positive time of the clock
  have hpos : ∀ᵐ s ∂μ, (0 : ℝ≥0) < s := by
    obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [hμ, hk]
    exact exponentialClockSum_succ_ae_pos rate k
  set D : ℝ := (8 * L + 9) * (1 + |ϑ|) with hD
  have hD0 : 0 ≤ D := mul_nonneg (add_nonneg (mul_nonneg (by norm_num) L.2) (by norm_num))
    (add_nonneg zero_le_one (abs_nonneg _))
  have hs : ∀ᵐ (s : ℝ≥0) ∂μ, ‖(∫ r, w r * (a r : ℂ)) - ∫ r, w r * (a (r * s) : ℂ)‖ ≤
      B * D * |(s : ℝ) - 1| := by
    filter_upwards [hpos] with s hs
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hwJ : Integrable (fun v ↦ w (v / s)) := hwi.comp_div hs'.ne'
    have e : ∫ r, w r * (a (r * s) : ℂ) = ∫ v, (((s : ℝ)⁻¹ : ℝ) : ℂ) * w (v / s) * (a v : ℂ) := by
      have h := Measure.integral_comp_mul_right (fun v ↦ w (v / s) * (a v : ℂ)) (s : ℝ)
      simp only [mul_div_cancel_right₀ _ hs'.ne'] at h
      rw [h, abs_of_pos (inv_pos.2 hs'), Complex.real_smul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun v ↦ by simp only [mul_assoc])
    have i1 := hwa (u := fun _ ↦ 0) hwi id measurable_id
    have i2 : Integrable (fun v ↦ (((s : ℝ)⁻¹ : ℝ) : ℂ) * w (v / s) * (a v : ℂ)) :=
      (hwJ.const_mul _).mul_bdd (c := B) ham.aestronglyMeasurable (ae_of_all _ hab)
    have hdiff : Integrable (fun v ↦ ‖w v - (((s : ℝ)⁻¹ : ℝ) : ℂ) * w (v / s)‖) :=
      (hwi.sub (hwJ.const_mul _)).norm
    rw [e, ← integral_sub (f := fun r ↦ w r * (a r : ℂ)) i1 i2]
    refine (norm_integral_le_of_norm_le (hdiff.const_mul B) (ae_of_all _ fun v ↦ ?_)).trans ?_
    · rw [← sub_mul, norm_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hab v) (norm_nonneg _)
    · rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lldec3_weight_diff hL h0 h1 ϑ hs') hB0
  have hmean : rate.1 * (1 : ℝ) = N := by rw [mul_one]; exact hrate
  obtain ⟨hti, htv⟩ := Invariance.llclt2_integral_abs_clock_sub rate hN one_pos hmean
  have h3 : ‖(∫ r, w r * (a r : ℂ)) - ∫ r, w r * (A r : ℂ)‖ ≤ B * D / Real.sqrt N := by
    have eA : ∫ r, w r * (A r : ℂ) = ∫ s, (∫ r, w r * (a (r * s) : ℂ)) ∂μ := by
      rw [← integral_integral_swap hprod]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      simp only [hA]
      rw [integral_const_mul, integral_complex_ofReal]
    have eC : ∫ r, w r * (a r : ℂ) = ∫ _ : ℝ≥0, (∫ r, w r * (a r : ℂ)) ∂μ := by
      rw [integral_const, probReal_univ, one_smul]
    have hi2 : Integrable (fun s : ℝ≥0 ↦ ∫ r, w r * (a (r * s) : ℂ)) μ := hprod.integral_prod_right
    have e4 : (∫ r, w r * (a r : ℂ)) - ∫ s : ℝ≥0, (∫ r, w r * (a (r * s) : ℂ)) ∂μ =
        ∫ s : ℝ≥0, ((∫ r, w r * (a r : ℂ)) - ∫ r, w r * (a (r * s) : ℂ)) ∂μ := by
      rw [integral_sub (integrable_const _) hi2, ← eC]
    rw [eA, e4]
    refine (norm_integral_le_of_norm_le (hti.const_mul (B * D)) hs).trans ?_
    rw [integral_const_mul, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left htv (mul_nonneg hB0 hD0)
  rw [hhat]
  have h4 := norm_le_norm_add_norm_sub' (∫ r, w r * (a r : ℂ)) (∫ r, w r * (A r : ℂ))
  linarith

end LagrangianIntermittency.Decay
