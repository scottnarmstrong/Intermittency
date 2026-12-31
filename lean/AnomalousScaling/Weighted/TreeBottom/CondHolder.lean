module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.MeanInequalities

/-!
# The conditional Hölder inequality for the conditional Lebesgue expectation

The inequality used in the proof of AZ Proposition `p.wt.tree`
(`sections/08-weighted.tex:576-578`): for conjugate exponents `p, q` and nonnegative `f, g`,
`E[fg | m] ≤ E[f^p | m]^{1/p} E[g^q | m]^{1/q}`, with no integrability assumption. It rests on
taking an `m`-measurable factor out of the conditional expectation.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}

/-- An `m`-measurable factor comes out of the conditional Lebesgue expectation. -/
theorem wtCondLExp_mul_of_measurable (hm : m ≤ m₀) [IsFiniteMeasure μ] {h X : Ω → ℝ≥0∞}
    (hh : Measurable[m] h) (hX : AEMeasurable X μ) :
    μ⁻[fun ω ↦ h ω * X ω | m] =ᵐ[μ] fun ω ↦ h ω * μ⁻[X | m] ω := by
  have hc : AEMeasurable (μ⁻[X | m]) μ := ((measurable_condLExp m μ X).mono hm le_rfl).aemeasurable
  have htrim : (μ.withDensity X).trim hm = (μ.withDensity (μ⁻[X | m])).trim hm := by
    refine @Measure.ext _ m _ _ fun s hs ↦ ?_
    rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, withDensity_apply _ (hm _ hs),
      withDensity_apply _ (hm _ hs), setLIntegral_condLExp hm μ X hs]
  have key : ∀ k : Ω → ℝ≥0∞, Measurable[m] k →
      ∫⁻ ω, k ω * X ω ∂μ = ∫⁻ ω, k ω * μ⁻[X | m] ω ∂μ := fun k hk ↦ by
    have hk₀ : Measurable k := hk.mono hm le_rfl
    have e : ∀ Z : Ω → ℝ≥0∞, AEMeasurable Z μ →
        ∫⁻ ω, k ω * Z ω ∂μ = ∫⁻ ω, k ω ∂(μ.withDensity Z).trim hm := fun Z hZ ↦ by
      rw [lintegral_trim hm hk, lintegral_withDensity_eq_lintegral_mul₀ hZ hk₀.aemeasurable]
      simp only [Pi.mul_apply, mul_comm]
    rw [e X hX, e _ hc, htrim]
  refine (ae_eq_condLExp hm μ _ (hh.mul (measurable_condLExp m μ X)) fun s hs ↦ ?_).symm
  have e : ∀ Z : Ω → ℝ≥0∞, ∫⁻ ω in s, h ω * Z ω ∂μ = ∫⁻ ω, s.indicator h ω * Z ω ∂μ := fun Z ↦ by
    rw [← lintegral_indicator (hm _ hs)]
    simp only [Set.indicator_mul_left]
  exact (e _).trans ((key _ (hh.indicator hs)).symm.trans (e X).symm)

/-- A function with `E[f^p | m] = 0` on an `m`-measurable set vanishes there. -/
private theorem wtAe_eq_zero_of_condLExp_rpow (hm : m ≤ m₀) [IsFiniteMeasure μ] {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∀ᵐ ω ∂μ, μ⁻[fun x ↦ f x ^ p | m] ω = 0 → f ω = 0 := by
  have hs : MeasurableSet[m] {ω | μ⁻[fun x ↦ f x ^ p | m] ω = 0} :=
    measurable_condLExp m μ _ (measurableSet_singleton 0)
  have h0 : ∫⁻ ω in {ω | μ⁻[fun x ↦ f x ^ p | m] ω = 0}, f ω ^ p ∂μ = 0 := by
    rw [← setLIntegral_condLExp hm μ _ hs]
    exact setLIntegral_eq_zero (hm _ hs) fun _ h ↦ h
  rw [lintegral_eq_zero_iff' (hf.pow_const p).restrict] at h0
  filter_upwards [(ae_restrict_iff' (hm _ hs)).1 h0] with ω hω h
  exact (ENNReal.rpow_eq_zero_iff_of_pos hp).1 (hω h)

/-- The conditional Hölder inequality. -/
theorem wtCondLExp_holder (hm : m ≤ m₀) [IsFiniteMeasure μ] {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∀ᵐ ω ∂μ, μ⁻[fun x ↦ f x * g x | m] ω ≤
      μ⁻[fun x ↦ f x ^ p | m] ω ^ (1 / p) * μ⁻[fun x ↦ g x ^ q | m] ω ^ (1 / q) := by
  set A := μ⁻[fun x ↦ f x ^ p | m] with hAdef
  set B := μ⁻[fun x ↦ g x ^ q | m] with hBdef
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hA : Measurable[m] A := measurable_condLExp _ _ _
  have hB : Measurable[m] B := measurable_condLExp _ _ _
  have hfg : AEMeasurable (fun x ↦ f x * g x) μ := hf.mul hg
  -- where one of the two conditional moments vanishes, so does the left side
  let Z : Set Ω := {ω | A ω = 0 ∨ B ω = 0}
  have hZ : MeasurableSet[m] Z :=
    (hA (measurableSet_singleton 0)).union (hB (measurableSet_singleton 0))
  have hzero : ∀ᵐ ω ∂μ, ω ∈ Z → μ⁻[fun x ↦ f x * g x | m] ω = 0 := by
    have h0 : (fun x ↦ Z.indicator 1 x * (f x * g x)) =ᵐ[μ] 0 := by
      filter_upwards [wtAe_eq_zero_of_condLExp_rpow hm hf hp,
        wtAe_eq_zero_of_condLExp_rpow hm hg hq] with ω h1 h2
      by_cases h : ω ∈ Z
      · rcases h with h | h
        · simp [h1 h]
        · simp [h2 h]
      · simp [h]
    have h1 := wtCondLExp_mul_of_measurable hm (h := Z.indicator 1)
      (measurable_const.indicator hZ) hfg
    filter_upwards [h1, condLExp_congr_ae (mΩ := m) h0] with ω h1 h2 h
    rw [h2, condLExp_zero, Set.indicator_of_mem h] at h1
    simpa using h1.symm
  -- elsewhere, normalize and apply Young's inequality
  let E : Set Ω := {ω | A ω ≠ 0 ∧ A ω ≠ ∞ ∧ B ω ≠ 0 ∧ B ω ≠ ∞}
  have hE : MeasurableSet[m] E :=
    (hA (measurableSet_singleton 0).compl).inter ((hA (measurableSet_singleton ∞).compl).inter
      ((hB (measurableSet_singleton 0).compl).inter (hB (measurableSet_singleton ∞).compl)))
  let a : Ω → ℝ≥0∞ := E.indicator fun ω ↦ (A ω)⁻¹ / ENNReal.ofReal p
  let b : Ω → ℝ≥0∞ := E.indicator fun ω ↦ (B ω)⁻¹ / ENNReal.ofReal q
  let c : Ω → ℝ≥0∞ := E.indicator fun ω ↦ (A ω)⁻¹ ^ (1 / p) * (B ω)⁻¹ ^ (1 / q)
  have ha : Measurable[m] a := (hA.inv.div_const _).indicator hE
  have hb : Measurable[m] b := (hB.inv.div_const _).indicator hE
  have hc : Measurable[m] c := ((hA.inv.pow_const _).mul (hB.inv.pow_const _)).indicator hE
  have hyoung : (fun x ↦ c x * (f x * g x)) ≤ᵐ[μ] fun x ↦ a x * f x ^ p + b x * g x ^ q := by
    refine ae_of_all _ fun x ↦ ?_
    by_cases h : x ∈ E
    · simp only [a, b, c, Set.indicator_of_mem h]
      have := ENNReal.young_inequality ((A x)⁻¹ ^ (1 / p) * f x) ((B x)⁻¹ ^ (1 / q) * g x) hpq
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
        one_div_mul_cancel hq.ne', ENNReal.rpow_one, ENNReal.rpow_one] at this
      calc _ = (A x)⁻¹ ^ (1 / p) * f x * ((B x)⁻¹ ^ (1 / q) * g x) := by ring
        _ ≤ _ := this
        _ = _ := by simp only [div_eq_mul_inv, mul_right_comm]
    · simp [c, h]
  have hfp : AEMeasurable (fun x ↦ f x ^ p) μ := hf.pow_const p
  have hgq : AEMeasurable (fun x ↦ g x ^ q) μ := hg.pow_const q
  have haf : AEMeasurable (fun x ↦ a x * f x ^ p) μ := (ha.mono hm le_rfl).aemeasurable.mul hfp
  filter_upwards [hzero, condLExp_mono (mΩ := m) hyoung,
    condLExp_add_left (mΩ := m) (fun x ↦ b x * g x ^ q) haf,
    wtCondLExp_mul_of_measurable hm hc hfg, wtCondLExp_mul_of_measurable hm ha hfp,
    wtCondLExp_mul_of_measurable hm hb hgq] with ω h0 hmono hadd hcω haω hbω
  by_cases hz : ω ∈ Z
  · rw [h0 hz]
    exact zero_le
  have hA0 : A ω ≠ 0 := fun h ↦ hz (.inl h)
  have hB0 : B ω ≠ 0 := fun h ↦ hz (.inr h)
  have hA1 : A ω ^ (1 / p) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hA0, hp, hp.le]
  have hB1 : B ω ^ (1 / q) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hB0, hq, hq.le]
  by_cases hAt : A ω = ∞
  · rw [hAt, ENNReal.top_rpow_of_pos (one_div_pos.2 hp), ENNReal.top_mul hB1]
    exact le_top
  by_cases hBt : B ω = ∞
  · rw [hBt, ENNReal.top_rpow_of_pos (one_div_pos.2 hq), ENNReal.mul_top hA1]
    exact le_top
  have h : ω ∈ E := ⟨hA0, hAt, hB0, hBt⟩
  have hone : a ω * A ω + b ω * B ω = 1 := by
    have e : ∀ x P : ℝ≥0∞, x ≠ 0 → x ≠ ∞ → x⁻¹ / P * x = P⁻¹ := fun x P h0 ht ↦ by
      rw [div_eq_mul_inv, mul_right_comm, ENNReal.inv_mul_cancel h0 ht, one_mul]
    simp only [a, b, Set.indicator_of_mem h, e _ _ hA0 hAt, e _ _ hB0 hBt]
    exact hpq.inv_add_inv_ennreal
  rw [hcω, show (fun x ↦ a x * f x ^ p + b x * g x ^ q) =
    (fun x ↦ a x * f x ^ p) + fun x ↦ b x * g x ^ q from rfl, hadd] at hmono
  rw [Pi.add_apply, haω, hbω, ← hAdef, ← hBdef, hone] at hmono
  simp only [c, Set.indicator_of_mem h, ENNReal.inv_rpow] at hmono
  rw [← ENNReal.mul_inv (.inl hA1) (.inr hB1), mul_comm,
    ← div_eq_mul_inv] at hmono
  have := (ENNReal.div_le_iff_le_mul (.inr ENNReal.one_ne_top) (.inr one_ne_zero)).1 hmono
  rwa [one_mul] at this

end AnomalousScaling.Weighted
