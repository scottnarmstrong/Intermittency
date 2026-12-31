module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The tail integral for the exponential moment in AZ 05:290 -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AnomalousScaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An exponential tail with prefactor A gives the exponential moment
bound on the half-rate range. The extended-real count is finite a.s. -/
theorem pre_count_exponential_moment {X : Ω → ℝ≥0∞} (hX : Measurable X)
    {A τ : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ)
    (htail : ∀ t : ℝ, 0 ≤ t →
      μ {ω | ENNReal.ofReal t < X ω} ≤ ENNReal.ofReal (A * Real.exp (-t / τ))) :
    (∀ᵐ ω ∂μ, X ω ≠ ∞) ∧ ∀ q : ℝ, 0 ≤ q → q ≤ (2 * τ)⁻¹ →
      Integrable (fun ω ↦ Real.exp (q * (X ω).toReal)) μ ∧
        ∫ ω, Real.exp (q * (X ω).toReal) ∂μ ≤ 1 + 2 * A * q * τ := by
  constructor
  · rw [ae_iff]
    push Not
    have h (t : ℝ) (ht : 0 ≤ t) :
        μ {ω | X ω = ∞} ≤ ENNReal.ofReal (A * Real.exp (-t / τ)) :=
      (measure_mono (fun ω hω ↦ by
        change X ω = ∞ at hω
        change ENNReal.ofReal t < X ω
        rw [hω]
        exact ENNReal.ofReal_lt_top)).trans (htail t ht)
    have hneg : Tendsto (fun t : ℝ ↦ -t / τ) atTop atBot :=
      (tendsto_div_const_atBot_of_pos hτ).2 tendsto_neg_atTop_atBot
    have hlim : Tendsto (fun t : ℝ ↦ A * Real.exp (-t / τ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
    have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    refine le_antisymm ?_ zero_le
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa only [ENNReal.ofReal_zero, Function.comp_def] using hlim')
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ h t ht)
  intro q hq hqτ
  let W (ω : Ω) := (X ω).toReal
  let g (t : ℝ) := q * Real.exp (q * t)
  have hg (t : ℝ) : 0 ≤ g t := mul_nonneg hq (Real.exp_pos _).le
  have hc : Continuous g := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hWm : Measurable W := hX.ennreal_toReal
  have hWn : 0 ≤ᵐ[μ] W := Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hWtail (t : ℝ) (ht : 0 ≤ t) :
      μ {ω | t < W ω} ≤ ENNReal.ofReal (A * Real.exp (-t / τ)) := by
    refine (measure_mono fun ω hω ↦ ?_).trans (htail t ht)
    change ENNReal.ofReal t < X ω
    by_contra! hle
    exact (not_lt_of_ge (ENNReal.toReal_le_of_le_ofReal ht hle)) hω
  have hqτ' : q * τ ≤ 1 / 2 := by
    have h : q * (2 * τ) ≤ 1 := (le_div_iff₀ (show 0 < 2 * τ by positivity)).1 (by rwa [one_div])
    linarith only [h, show q * (2 * τ) = 2 * (q * τ) by ring]
  let b := τ⁻¹ - q
  have hb : 0 < b := by
    have h : 0 < b * τ := by
      dsimp only [b]
      rw [sub_mul, inv_mul_cancel₀ hτ.ne']
      linarith only [hqτ']
    exact pos_of_mul_pos_left h hτ.le
  have hbτ : 1 / 2 ≤ b * τ := by
    dsimp only [b]
    rw [sub_mul, inv_mul_cancel₀ hτ.ne']
    linarith only [hqτ']
  have hFTC (v : ℝ) : ∫ t in (0 : ℝ)..v, g t = Real.exp (q * v) - 1 := by
    have hderiv (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) v) :
        HasDerivAt (fun z ↦ Real.exp (q * z)) (g t) t := by
      simpa only [g, id_eq, mul_one, mul_comm] using ((hasDerivAt_id t).const_mul q).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable ..),
      mul_zero, Real.exp_zero]
  have hsplit (ω : Ω) : ENNReal.ofReal (Real.exp (q * W ω)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..W ω, g t) + 1 := by
    rw [hFTC, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add
      (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hq ENNReal.toReal_nonneg))) zero_le_one,
      sub_add_cancel]
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ hWn hWm.aemeasurable
    (fun t _ ↦ hc.intervalIntegrable 0 t) (Eventually.of_forall hg)
  have hrest : ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < W ω} * ENNReal.ofReal (g t) ≤
      ENNReal.ofReal (2 * A * q * τ) := by
    have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        μ {ω | t < W ω} * ENNReal.ofReal (g t) ≤
          ENNReal.ofReal (A * q * Real.exp (-b * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine (mul_le_mul_left (hWtail t ht.le) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [g, b]
      rw [show -(τ⁻¹ - q) * t = -t / τ + q * t by ring, Real.exp_add]
      ring
    have hint : IntegrableOn (fun t ↦ A * q * Real.exp (-b * t)) (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0).const_mul _
    refine (lintegral_mono_ae hbound).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
      integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hb), mul_zero, Real.exp_zero]
    apply ENNReal.ofReal_le_ofReal
    have hle : b⁻¹ ≤ 2 * τ := by
      rw [← one_div, div_le_iff₀ hb]
      nlinarith only [hbτ]
    calc
      _ = A * q * b⁻¹ := by rw [div_neg, neg_div, neg_neg, div_eq_mul_inv, one_mul]
      _ ≤ A * q * (2 * τ) := mul_le_mul_of_nonneg_left hle (mul_nonneg hA hq)
      _ = _ := by ring
  have hmain : ∫⁻ ω, ENNReal.ofReal (Real.exp (q * W ω)) ∂μ ≤
      ENNReal.ofReal (1 + 2 * A * q * τ) := by
    simp_rw [hsplit]
    rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ, hlayer,
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    exact (add_le_add_left hrest 1).trans_eq (add_comm _ _)
  have hn : 0 ≤ᵐ[μ] fun ω ↦ Real.exp (q * W ω) := Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  have hm := (hWm.const_mul q).exp.aestronglyMeasurable (μ := μ)
  have hi : Integrable (fun ω ↦ Real.exp (q * W ω)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hm hn).1 (ne_of_lt (hmain.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain).trans_eq (ENNReal.toReal_ofReal (by positivity))

end AnomalousScaling
