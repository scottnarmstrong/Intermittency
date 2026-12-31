module

public import AnomalousScaling.Common.SubGaussian.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul

/-!
# The conditional sub-Gaussian norm

AZ, Lemma `l.pre.shell`(b) and Sections 9 and 13: `X` has conditional `ψ₂` norm at most a
`m`-measurable `a` given the σ-algebra `m`. It is expressed with the conditional expectation:
`E[exp (|X|² / a²) | m] ≤ 2`, and `X = 0` where `a = 0`
(`AnomalousScaling.SubGaussian.condPsi2Le_comp_iff` identifies it with the norm under the conditional law).

This file has the monotonicity, the triangle inequality and the conditional form of the moment
bound of Lemma 5.8(a).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.SubGaussian

variable {Ω E : Type*}

/-- `X` has conditional `ψ₂` norm at most the `m`-measurable function `a`, given `m`. -/
@[expose] def CondPsi2Le [Norm E] (X : Ω → E) (a : Ω → ℝ) (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) : Prop :=
  Measurable[m] a ∧ (∀ᵐ ω ∂μ, 0 ≤ a ω ∧ (a ω = 0 → ‖X ω‖ = 0)) ∧
    μ⁻[fun ω => ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / a ω ^ 2)) | m] ≤ᵐ[μ] fun _ => 2

variable {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private theorem condLExp_le_of_setLIntegral_le [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {f g : Ω → ℝ≥0∞} (hg : Measurable[m] g)
    (h : ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂μ ≤ ∫⁻ ω in s, g ω ∂μ) :
    μ⁻[f | m] ≤ᵐ[μ] g := by
  refine ae_le_of_ae_le_trim (hm := hm)
    (ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_condLExp _ _ _) fun s hs _ => ?_)
  rw [setLIntegral_condLExp_trim hm _ _ hs, setLIntegral_trim hm hg hs]
  exact h s hs

section Norm

variable [NormedAddCommGroup E] {X Y : Ω → E} {a b : Ω → ℝ}

private theorem aemeasurable_ofReal_exp (hm : m ≤ mΩ) (hX : AEStronglyMeasurable X μ)
    (ha : Measurable[m] a) :
    AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / a ω ^ 2))) μ := by
  have := hX.norm.aemeasurable
  have := (ha.mono hm le_rfl).aemeasurable (μ := μ)
  fun_prop

/-- The defining inequality with an `m`-measurable weight pulled out of the conditional
expectation. -/
private theorem CondPsi2Le.lintegral_mul_le [IsFiniteMeasure μ] (h : CondPsi2Le X a m μ) (hm : m ≤ mΩ)
    (hX : AEStronglyMeasurable X μ) {g : Ω → ℝ≥0∞} (hg : Measurable[m] g) :
    ∫⁻ ω, g ω * ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / a ω ^ 2)) ∂μ ≤ 2 * ∫⁻ ω, g ω ∂μ := by
  set f := fun ω => ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / a ω ^ 2)) with hf
  have hfm : AEMeasurable f μ := aemeasurable_ofReal_exp hm hX h.1
  have hle : (μ.withDensity f).trim hm ≤ (2 : ℝ≥0∞) • μ.trim hm := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.smul_apply, trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs,
      withDensity_apply _ (hm s hs), ← setLIntegral_condLExp hm μ f hs, smul_eq_mul,
      ← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae h.2.2)
  have := lintegral_mono' hle (le_refl g)
  rw [lintegral_smul_measure, lintegral_trim hm hg, lintegral_trim hm hg,
    lintegral_withDensity_eq_lintegral_mul₀ hfm (hg.mono hm le_rfl).aemeasurable] at this
  simpa only [Pi.mul_apply, mul_comm (f _), smul_eq_mul] using this

/-- Monotonicity in the variable and in the bound. -/
theorem CondPsi2Le.mono {F : Type*} [NormedAddCommGroup F] {Z : Ω → F}
    (h : CondPsi2Le Y a m μ) (hZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ ‖Y ω‖) (hb : Measurable[m] b)
    (hab : ∀ᵐ ω ∂μ, a ω ≤ b ω) : CondPsi2Le Z b m μ := by
  refine ⟨hb, ?_, (condLExp_mono ?_).trans h.2.2⟩
  · filter_upwards [h.2.1, hZ, hab] with ω h0 hZ hab
    refine ⟨h0.1.trans hab, fun hb0 => le_antisymm ?_ (norm_nonneg _)⟩
    exact hZ.trans_eq (h0.2 (le_antisymm (hab.trans_eq hb0) h0.1))
  · filter_upwards [h.2.1, hZ, hab] with ω h0 hZ hab
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rcases h0.1.eq_or_lt with ha0 | ha0
    · have : ‖Z ω‖ = 0 := le_antisymm (hZ.trans_eq (h0.2 ha0.symm)) (norm_nonneg _)
      rw [this, zero_pow two_ne_zero, zero_div]
      positivity
    · gcongr

theorem condPsi2Le_zero [IsFiniteMeasure μ] (hm : m ≤ mΩ) :
    CondPsi2Le (fun _ => (0 : E)) (fun _ => 0) m μ := by
  refine ⟨measurable_const, .of_forall fun _ => ⟨le_rfl, fun _ => norm_zero⟩, ?_⟩
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    Real.exp_zero, ENNReal.ofReal_one]
  rw [condLExp_const hm]
  exact .of_forall fun _ => one_le_two

private theorem exp_norm_add_sq_le (x y : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : s = 0 → ‖x‖ = 0) (hy : t = 0 → ‖y‖ = 0) :
    Real.exp (‖x + y‖ ^ 2 / (s + t) ^ 2) ≤ s / (s + t) * Real.exp (‖x‖ ^ 2 / s ^ 2) +
      (1 - s / (s + t)) * Real.exp (‖y‖ ^ 2 / t ^ 2) := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp [norm_eq_zero.1 (hx rfl)]
  rcases ht.eq_or_lt with rfl | ht'
  · simp [norm_eq_zero.1 (hy rfl), div_self hs'.ne']
  have hst : 0 < s + t := add_pos hs' ht'
  set w := s / (s + t) with hw
  have hw0 : 0 ≤ w := by positivity
  have hv : 1 - w = t / (s + t) := by rw [hw]; field_simp; ring
  have hv0 : 0 ≤ 1 - w := by rw [hv]; positivity
  have hq : ‖x + y‖ / (s + t) ≤ w * (‖x‖ / s) + (1 - w) * (‖y‖ / t) := by
    have : w * (‖x‖ / s) + (1 - w) * (‖y‖ / t) = (‖x‖ + ‖y‖) / (s + t) := by
      rw [hv, hw]
      field_simp
    rw [this]
    gcongr
    exact norm_add_le _ _
  have hsq := (pow_le_pow_left₀ (by positivity) hq 2).trans
    ((Even.convexOn_pow (𝕜 := ℝ) even_two).2 (Set.mem_univ (‖x‖ / s))
      (Set.mem_univ (‖y‖ / t)) hw0 hv0 (add_sub_cancel w 1))
  simp only [div_pow, smul_eq_mul] at hsq
  exact (Real.exp_le_exp.2 hsq).trans
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hw0 hv0 (add_sub_cancel w 1))

/-- The triangle inequality. -/
theorem CondPsi2Le.add [IsFiniteMeasure μ] (hX : CondPsi2Le X a m μ) (hY : CondPsi2Le Y b m μ)
    (hm : m ≤ mΩ) (hXm : AEStronglyMeasurable X μ) (hYm : AEStronglyMeasurable Y μ) :
    CondPsi2Le (fun ω => X ω + Y ω) (fun ω => a ω + b ω) m μ := by
  have ham : Measurable[m] a := hX.1
  have hbm : Measurable[m] b := hY.1
  refine ⟨ham.add hbm, ?_, ?_⟩
  · filter_upwards [hX.2.1, hY.2.1] with ω h1 h2
    refine ⟨add_nonneg h1.1 h2.1, fun h => ?_⟩
    obtain ⟨ha0, hb0⟩ := (add_eq_zero_iff_of_nonneg h1.1 h2.1).1 h
    rw [norm_eq_zero.1 (h1.2 ha0), norm_eq_zero.1 (h2.2 hb0), add_zero, norm_zero]
  refine condLExp_le_of_setLIntegral_le hm measurable_const fun s hs => ?_
  set w := fun ω => ENNReal.ofReal (a ω / (a ω + b ω)) with hw
  have hwm : Measurable[m] w := (ham.div (ham.add hbm)).ennreal_ofReal
  have h1w : Measurable[m] fun ω => 1 - w ω := hwm.const_sub 1
  set f := fun ω => ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / a ω ^ 2)) with hf
  set g := fun ω => ENNReal.ofReal (Real.exp (‖Y ω‖ ^ 2 / b ω ^ 2)) with hg
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp (‖X ω + Y ω‖ ^ 2 / (a ω + b ω) ^ 2))
      ≤ w ω * f ω + (1 - w ω) * g ω := by
    filter_upwards [hX.2.1, hY.2.1] with ω h1 h2
    have hr0 : 0 ≤ a ω / (a ω + b ω) := div_nonneg h1.1 (add_nonneg h1.1 h2.1)
    have hr1 : a ω / (a ω + b ω) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_right h2.1) (add_nonneg h1.1 h2.1)
    have e : 1 - w ω = ENNReal.ofReal (1 - a ω / (a ω + b ω)) := by
      rw [ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_one]
    rw [e, hw, hf, hg, ← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul (sub_nonneg.2 hr1),
      ← ENNReal.ofReal_add (mul_nonneg hr0 (Real.exp_nonneg _))
        (mul_nonneg (sub_nonneg.2 hr1) (Real.exp_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (exp_norm_add_sq_le _ _ h1.1 h2.1 h1.2 h2.2)
  have hwf : AEMeasurable (fun ω => s.indicator w ω * f ω) μ :=
    (((hwm.indicator hs).mono hm le_rfl).aemeasurable).mul (aemeasurable_ofReal_exp hm hXm ham)
  calc _ ≤ ∫⁻ ω in s, w ω * f ω + (1 - w ω) * g ω ∂μ :=
        lintegral_mono_ae (ae_restrict_of_ae hpt)
    _ = ∫⁻ ω, s.indicator w ω * f ω + s.indicator (fun ω => 1 - w ω) ω * g ω ∂μ := by
        rw [← lintegral_indicator (hm s hs)]
        refine lintegral_congr fun ω => ?_
        by_cases h : ω ∈ s <;> simp [h]
    _ ≤ 2 * (∫⁻ ω, s.indicator w ω ∂μ) +
          2 * ∫⁻ ω, s.indicator (fun ω => 1 - w ω) ω ∂μ := by
        rw [lintegral_add_left' hwf]
        exact add_le_add (hX.lintegral_mul_le hm hXm (hwm.indicator hs))
          (hY.lintegral_mul_le hm hYm (h1w.indicator hs))
    _ = ∫⁻ _ in s, 2 ∂μ := by
        rw [← mul_add, ← lintegral_add_left ((hwm.indicator hs).mono hm le_rfl),
          setLIntegral_const, ← lintegral_indicator_one (hm s hs)]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hX.2.1, hY.2.1] with ω h1 h2
        have : w ω ≤ 1 := ENNReal.ofReal_le_one.2 <|
          div_le_one_of_le₀ (le_add_of_nonneg_right h2.1) (add_nonneg h1.1 h2.1)
        by_cases h : ω ∈ s <;> simp [h, add_tsub_cancel_of_le this]

/-- The triangle inequality for a finite sum. -/
theorem condPsi2Le_sum [IsFiniteMeasure μ] (hm : m ≤ mΩ) {ι : Type*} (s : Finset ι)
    {X : ι → Ω → E} {a : ι → Ω → ℝ} (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (h : ∀ i ∈ s, CondPsi2Le (X i) (a i) m μ) :
    CondPsi2Le (fun ω => ∑ i ∈ s, X i ω) (fun ω => ∑ i ∈ s, a i ω) m μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using condPsi2Le_zero hm
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hX h
    exact h.1.add (ih hX.2 h.2) hm hX.1 (Finset.aestronglyMeasurable_fun_sum s hX.2)

/-- AZ, Lemma 5.8(a), conditionally: `E[|X|^q | m] ≤ (2 √q a)^q`. -/
theorem CondPsi2Le.condLExp_enorm_rpow_le [IsFiniteMeasure μ] (h : CondPsi2Le X a m μ)
    (hm : m ≤ mΩ) (hX : AEStronglyMeasurable X μ) {q : ℝ} (hq : 1 ≤ q) :
    μ⁻[fun ω => ‖X ω‖ₑ ^ q | m] ≤ᵐ[μ] fun ω => ENNReal.ofReal (2 * √q * a ω) ^ q := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have ham : Measurable[m] a := h.1
  refine condLExp_le_of_setLIntegral_le hm
    ((ham.const_mul _).ennreal_ofReal.pow_const q) fun s hs => ?_
  set g := fun ω => ENNReal.ofReal (√q * a ω) ^ q with hg
  have hgm : Measurable[m] g := (ham.const_mul _).ennreal_ofReal.pow_const q
  -- `x ≤ e^{x²}` at `x = |X| / (√q a)`, raised to the power `q`
  have hpt : ∀ᵐ ω ∂μ, ‖X ω‖ₑ ^ q
      ≤ g ω * ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / a ω ^ 2)) := by
    filter_upwards [h.2.1] with ω h0
    rcases h0.1.eq_or_lt with ha0 | ha0
    · rw [norm_eq_zero.1 (h0.2 ha0.symm), enorm_zero, ENNReal.zero_rpow_of_pos hq0]
      exact zero_le
    have hb : 0 < √q * a ω := mul_pos (Real.sqrt_pos.2 hq0) ha0
    set u := ‖X ω‖ / (√q * a ω) with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ Real.exp (u ^ 2) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith [sq_nonneg (u - 1)]
    have he : u ^ q ≤ Real.exp (‖X ω‖ ^ 2 / a ω ^ 2) := by
      refine (Real.rpow_le_rpow hu0 hu1 hq0.le).trans_eq ?_
      rw [← Real.exp_mul, hu, div_pow, mul_pow, Real.sq_sqrt hq0.le]
      congr 1
      field_simp
    have e : ‖X ω‖ₑ = ENNReal.ofReal (√q * a ω) * ENNReal.ofReal u := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hb.le, hu, mul_div_cancel₀ _ hb.ne']
    rw [e, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg hu0 hq0.le]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal he) _
  have h2 : (2 : ℝ≥0∞) ≤ 2 ^ q := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le one_le_two hq
  calc _ ≤ ∫⁻ ω, s.indicator g ω * ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / a ω ^ 2)) ∂μ := by
        rw [← lintegral_indicator (hm s hs)]
        refine lintegral_mono_ae (hpt.mono fun ω hω => ?_)
        by_cases hs : ω ∈ s <;> simp [hs, hω]
    _ ≤ 2 * ∫⁻ ω in s, g ω ∂μ := by
        rw [← lintegral_indicator (hm s hs)]
        exact h.lintegral_mul_le hm hX (hgm.indicator hs)
    _ ≤ ∫⁻ ω in s, 2 ^ q * g ω ∂μ := by
        rw [lintegral_const_mul _ (hgm.mono hm le_rfl)]
        exact mul_le_mul_left h2 _
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        rw [hg, mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          ENNReal.mul_rpow_of_nonneg _ _ hq0.le]

/-- The moment bound after integration: `‖X‖_{L^q} ≤ 2 √q ‖a‖_{L^q}`. -/
theorem CondPsi2Le.eLpNorm'_le [IsFiniteMeasure μ] (h : CondPsi2Le X a m μ) (hm : m ≤ mΩ)
    (hX : AEStronglyMeasurable X μ) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm' X q μ ≤ ENNReal.ofReal (2 * √q) * eLpNorm' a q μ := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hc : 0 ≤ 2 * √q := by positivity
  have h1 : ∫⁻ ω, ‖X ω‖ₑ ^ q ∂μ
      ≤ ENNReal.ofReal (2 * √q) ^ q * ∫⁻ ω, ‖a ω‖ₑ ^ q ∂μ := by
    rw [← lintegral_condLExp hm μ, ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono_ae ?_
    filter_upwards [h.condLExp_enorm_rpow_le hm hX hq, h.2.1] with ω hω h0
    rwa [Real.enorm_of_nonneg h0.1, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← ENNReal.ofReal_mul hc]
  simp only [eLpNorm'_eq_lintegral_enorm]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

end Norm

end AnomalousScaling.SubGaussian
