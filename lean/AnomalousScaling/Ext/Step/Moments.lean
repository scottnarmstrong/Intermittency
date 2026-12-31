module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Moment combinations for *The multifractal structure*, §6.1

The measure can include the normalized cell average. For the mixed term, the
multiplier norm supplies an additional density in Hölder's inequality.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AnomalousScaling.Step

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem step_memLp_of_moment {ν : Measure Ω} {q : ℝ} (hq : 0 < q)
    {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    (hi : Integrable (fun ω ↦ f ω ^ q) ν) : MemLp f (ENNReal.ofReal q) ν := by
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (by simp [hq.not_ge]) ENNReal.ofReal_ne_top).1
  simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_of_nonneg (hn _)] using hi

private theorem step_weighted_holder {p : ℝ} (hp : 1 ≤ p)
    {a b weight : Ω → ℝ≥0}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable weight)
    (hA : Integrable (fun ω ↦ (a ω : ℝ) ^ p * (weight ω : ℝ)) μ)
    (hB : Integrable (fun ω ↦ (b ω : ℝ) ^ p * (weight ω : ℝ)) μ) :
    Integrable (fun ω ↦ (a ω : ℝ) * (b ω : ℝ) ^ (p - 1) * (weight ω : ℝ)) μ ∧
      (∫ ω, (a ω : ℝ) * (b ω : ℝ) ^ (p - 1) * (weight ω : ℝ) ∂μ) ≤
        (∫ ω, (a ω : ℝ) ^ p * (weight ω : ℝ) ∂μ) ^ (1 / p) *
          (∫ ω, (b ω : ℝ) ^ p * (weight ω : ℝ) ∂μ) ^ ((p - 1) / p) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, div_one, zero_div]
      using And.intro hA (le_refl (∫ ω, (a ω : ℝ) * (weight ω : ℝ) ∂μ))
  let ν := μ.withDensity (fun ω ↦ (weight ω : ℝ≥0∞))
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp').2 rfl
  have hp₀ : 0 < p := hpq.pos
  have he : (p - 1) * q = p := by dsimp [q]; field_simp
  have hq : 1 / q = (p - 1) / p := by simp [q]
  let f (ω : Ω) : ℝ := a ω
  let g (ω : Ω) : ℝ := (b ω : ℝ) ^ (p - 1)
  have hg (ω : Ω) : g ω ^ q = (b ω : ℝ) ^ p := by
    dsimp only [g]
    rw [← Real.rpow_mul (NNReal.coe_nonneg _), he]
  have hfi : MemLp f (ENNReal.ofReal p) ν := by
    refine step_memLp_of_moment hp₀ ha.coe_nnreal_real (fun _ ↦ NNReal.coe_nonneg _) ?_
    apply (integrable_withDensity_iff_integrable_smul hw).2
    simpa only [NNReal.smul_def, smul_eq_mul, f, mul_comm] using hA
  have hgi : MemLp g (ENNReal.ofReal q) ν := by
    refine step_memLp_of_moment hpq.symm.pos
      (hb.coe_nnreal_real.pow_const _) (fun _ ↦ by dsimp [g]; positivity) ?_
    simp only [hg]
    apply (integrable_withDensity_iff_integrable_smul hw).2
    simpa only [NNReal.smul_def, smul_eq_mul, mul_comm] using hB
  have hν := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun ω ↦ show 0 ≤ f ω from NNReal.coe_nonneg _)
    (ae_of_all _ fun ω ↦ show 0 ≤ g ω by dsimp [g]; positivity) hfi hgi
  simp only [hg, ν, integral_withDensity_eq_integral_smul hw, NNReal.smul_def,
    smul_eq_mul, f, g, mul_comm (↑(weight _) : ℝ), hq] at hν
  let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  refine ⟨?_, hν⟩
  have hi : Integrable (fun ω ↦ f ω * g ω) ν := hfi.integrable_mul hgi
  have := (integrable_withDensity_iff_integrable_smul hw).1 hi
  simpa only [NNReal.smul_def, smul_eq_mul, f, g, mul_comm (↑(weight _) : ℝ)] using this

private theorem step_weighted_holder_rate {p γ K α β : ℝ} (hp : 1 ≤ p)
    (hγ : 0 < γ) (hK : 0 ≤ K) {a b weight : Ω → ℝ≥0}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable weight)
    (hA : Integrable (fun ω ↦ (a ω : ℝ) ^ p * (weight ω : ℝ)) μ)
    (hB : Integrable (fun ω ↦ (b ω : ℝ) ^ p * (weight ω : ℝ)) μ)
    (hAb : (∫ ω, (a ω : ℝ) ^ p * (weight ω : ℝ) ∂μ) ≤ K * γ ^ α)
    (hBb : (∫ ω, (b ω : ℝ) ^ p * (weight ω : ℝ) ∂μ) ≤ K * γ ^ β) :
    Integrable (fun ω ↦ (a ω : ℝ) * (b ω : ℝ) ^ (p - 1) * (weight ω : ℝ)) μ ∧
      (∫ ω, (a ω : ℝ) * (b ω : ℝ) ^ (p - 1) * (weight ω : ℝ) ∂μ) ≤
        K * γ ^ (α / p + β * ((p - 1) / p)) := by
  have h := step_weighted_holder hp ha hb hw hA hB
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ (K * γ ^ α) ^ (1 / p) * (K * γ ^ β) ^ ((p - 1) / p) := by
      have hAb₀ : 0 ≤ ∫ ω, (a ω : ℝ) ^ p * (weight ω : ℝ) ∂μ :=
        integral_nonneg fun _ ↦ by positivity
      have hBb₀ : 0 ≤ ∫ ω, (b ω : ℝ) ^ p * (weight ω : ℝ) ∂μ :=
        integral_nonneg fun _ ↦ by positivity
      gcongr
    _ = K * γ ^ (α / p + β * ((p - 1) / p)) := by
      rw [Real.mul_rpow hK (by positivity), Real.mul_rpow hK (by positivity),
        ← Real.rpow_mul hγ.le, ← Real.rpow_mul hγ.le]
      have hsum : 1 / p + (p - 1) / p = 1 := by
        rw [← add_div]; field_simp; ring
      rw [mul_mul_mul_comm, ← Real.rpow_add' hK (by rw [hsum]; exact one_ne_zero),
        ← Real.rpow_add hγ, hsum, Real.rpow_one, ← div_eq_mul_one_div]

/-- The two moments with one multiplier weight give the mixed term at order
γ. The endpoint p = 1 uses the first moment directly. -/
theorem step_mixed_moment_of_relative_bounds {p γ C S : ℝ} (hp : 1 ≤ p) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hS : 0 ≤ S) {r η σ : Ω → ℝ≥0}
    (hr : Measurable r) (hη : Measurable η) (hσ : Measurable σ)
    (hR : Integrable (fun ω ↦ (r ω : ℝ) ^ p * (σ ω : ℝ)) μ ∧
      (∫ ω, (r ω : ℝ) ^ p * (σ ω : ℝ) ∂μ) ≤ C * γ ^ ((p + 1) / 2) * S)
    (hE : Integrable (fun ω ↦ (η ω : ℝ) ^ p * (σ ω : ℝ)) μ ∧
      (∫ ω, (η ω : ℝ) ^ p * (σ ω : ℝ) ∂μ) ≤ C * γ ^ ((1 : ℝ) / 2) * S) :
    Integrable (fun ω ↦ (η ω : ℝ) ^ (p - 1) * (r ω : ℝ) * (σ ω : ℝ)) μ ∧
      (∫ ω, (η ω : ℝ) ^ (p - 1) * (r ω : ℝ) * (σ ω : ℝ) ∂μ) ≤ C * γ * S := by
  have h := step_weighted_holder_rate hp hγ (mul_nonneg hC hS) hr hη hσ hR.1 hE.1
    (by simpa only [mul_right_comm C] using hR.2)
    (by simpa only [mul_right_comm C] using hE.2)
  have hpow : (p + 1) / 2 / p + 1 / 2 * ((p - 1) / p) = 1 := by
    have hp₀ : p ≠ 0 := by linarith
    field_simp
    ring
  simpa only [hpow, Real.rpow_one, mul_right_comm C,
    mul_comm (↑(r _) : ℝ)] using h

/-- The two weighted remainder moments control the large-remainder cost. -/
theorem step_large_moment_of_relative_bounds {p γ C S : ℝ} (hp : 1 ≤ p)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hC : 0 ≤ C) (hS : 0 ≤ S)
    {r σ : Ω → ℝ≥0}
    (h₁ : Integrable (fun ω ↦ (r ω : ℝ) ^ p * (σ ω : ℝ)) μ ∧
      (∫ ω, (r ω : ℝ) ^ p * (σ ω : ℝ) ∂μ) ≤ C * γ ^ ((p + 1) / 2) * S)
    (hpw : Integrable (fun ω ↦ (r ω : ℝ) ^ p * (σ ω : ℝ) ^ p) μ ∧
      (∫ ω, (r ω : ℝ) ^ p * (σ ω : ℝ) ^ p ∂μ) ≤ C * γ ^ ((p + p) / 2) * S) :
    Integrable (fun ω ↦ (r ω : ℝ) ^ p * ((σ ω : ℝ) + (σ ω : ℝ) ^ p)) μ ∧
      (∫ ω, (r ω : ℝ) ^ p * ((σ ω : ℝ) + (σ ω : ℝ) ^ p) ∂μ) ≤ 2 * C * γ * S := by
  have hγpow (q : ℝ) (hq : 1 ≤ q) : γ ^ q ≤ γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ hq
  simp_rw [mul_add]
  refine ⟨h₁.1.add hpw.1, ?_⟩
  rw [integral_add h₁.1 hpw.1]
  calc
    _ ≤ C * γ ^ ((p + 1) / 2) * S + C * γ ^ ((p + p) / 2) * S :=
      add_le_add h₁.2 hpw.2
    _ ≤ C * γ * S + C * γ * S := by
      have hA := hγpow ((p + 1) / 2) (by linarith)
      have hB := hγpow ((p + p) / 2) (by linarith)
      gcongr
    _ = _ := by ring

/-- The Hölder estimate and the pure remainder moment control the full
majorant for the increment due to the final remainder. -/
theorem step_final_moment_of_relative_bounds {p γ C S : ℝ} (hp : 1 ≤ p)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hC : 0 ≤ C) (hS : 0 ≤ S)
    {v w : Ω → ℝ≥0} (hv : Measurable v) (hw : Measurable w)
    (hV : Integrable (fun ω ↦ (v ω : ℝ) ^ p) μ ∧
      (∫ ω, (v ω : ℝ) ^ p ∂μ) ≤ C * S)
    (hW : Integrable (fun ω ↦ (w ω : ℝ) ^ p) μ ∧
      (∫ ω, (w ω : ℝ) ^ p ∂μ) ≤ C * γ ^ p * S) :
    Integrable (fun ω ↦ (v ω : ℝ) ^ (p - 1) * (w ω : ℝ) + (w ω : ℝ) ^ p) μ ∧
      (∫ ω, (v ω : ℝ) ^ (p - 1) * (w ω : ℝ) + (w ω : ℝ) ^ p ∂μ) ≤ 2 * C * γ * S := by
  have hp₀ : p ≠ 0 := by linarith
  have h := step_weighted_holder_rate (μ := μ) (β := 0) hp hγ (mul_nonneg hC hS)
    hw hv (measurable_const (a := (1 : ℝ≥0)))
    (by simpa only [NNReal.coe_one, mul_one] using hW.1)
    (by simpa only [NNReal.coe_one, mul_one] using hV.1)
    (by simpa only [NNReal.coe_one, mul_one, mul_right_comm C] using hW.2)
    (by simpa only [NNReal.coe_one, mul_one, Real.rpow_zero] using hV.2)
  have hM : Integrable (fun ω ↦ (v ω : ℝ) ^ (p - 1) * (w ω : ℝ)) μ ∧
      (∫ ω, (v ω : ℝ) ^ (p - 1) * (w ω : ℝ) ∂μ) ≤ C * γ * S := by
    simpa only [NNReal.coe_one, mul_one, zero_mul, add_zero, div_self hp₀, Real.rpow_one,
      mul_right_comm C, mul_comm (↑(w _) : ℝ)] using h
  have hγp : γ ^ p ≤ γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ hp
  have hWp := hW.2.trans (show C * γ ^ p * S ≤ C * γ * S by gcongr)
  refine ⟨hM.1.add hW.1, ?_⟩
  rw [integral_add hM.1 hW.1]
  linarith only [hM.2, hWp]

private theorem step_add_norm_moment {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) {a b : Ω → E}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (haP : Integrable (fun ω ↦ ‖a ω‖ ^ p) μ) (hbP : Integrable (fun ω ↦ ‖b ω‖ ^ p) μ) :
    Integrable (fun ω ↦ ‖a ω + b ω‖ ^ p) μ ∧
      (∫ ω, ‖a ω + b ω‖ ^ p ∂μ) ≤
        2 * ((∫ ω, ‖a ω‖ ^ p ∂μ) + ∫ ω, ‖b ω‖ ^ p ∂μ) := by
  have hp₀ : 0 ≤ p := by linarith
  have htwo : (2 : ℝ) ^ (p - 1) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (show p - 1 ≤ 1 by linarith)
  have hPt (ω : Ω) : ‖a ω + b ω‖ ^ p ≤ 2 * (‖a ω‖ ^ p + ‖b ω‖ ^ p) := by
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow ‖a ω‖₊ ‖b ω‖₊ hp
    have h' : (‖a ω‖ + ‖b ω‖) ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖a ω‖ ^ p + ‖b ω‖ ^ p) := by
      exact_mod_cast h
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp₀).trans (h'.trans (by gcongr))
  have hM : AEStronglyMeasurable (fun ω ↦ ‖a ω + b ω‖ ^ p) μ :=
    ((Real.continuous_rpow_const hp₀).comp continuous_norm).comp_aestronglyMeasurable (ha.add hb)
  have hI := (haP.add hbP).const_mul 2
  have hSum : Integrable (fun ω ↦ ‖a ω + b ω‖ ^ p) μ :=
    hI.mono' hM (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hPt ω)
  refine ⟨hSum, ?_⟩
  rw [← integral_add haP hbP, ← integral_const_mul]
  exact integral_mono hSum hI hPt

/-- The unweighted relative remainder moment and the multiplier moment of order
p control the observations used before removing the final remainder. -/
theorem step_updated_moments_of_relative_bounds {E : Type*} [NormedAddCommGroup E]
    {p γ C S : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hC : 0 ≤ C) (hS : 0 ≤ S) {z r s : Ω → E} {η σ : Ω → ℝ≥0}
    (hz : AEStronglyMeasurable z μ) (hr : AEStronglyMeasurable r μ)
    (hs : AEStronglyMeasurable s μ) (hs_bound : ∀ᵐ ω ∂μ, ‖s ω‖ ≤ (η ω : ℝ) * (σ ω : ℝ))
    (hZ : Integrable (fun ω ↦ ‖z ω‖ ^ p) μ ∧ (∫ ω, ‖z ω‖ ^ p ∂μ) ≤ C * S)
    (hR : Integrable (fun ω ↦ ‖r ω‖ ^ p) μ ∧ (∫ ω, ‖r ω‖ ^ p ∂μ) ≤ C * γ ^ (p / 2) * S)
    (hE : Integrable (fun ω ↦ (η ω : ℝ) ^ p * (σ ω : ℝ) ^ p) μ ∧
      (∫ ω, (η ω : ℝ) ^ p * (σ ω : ℝ) ^ p ∂μ) ≤ C * γ ^ (p / 2) * S) :
    (Integrable (fun ω ↦ ‖z ω + r ω‖ ^ p) μ ∧ (∫ ω, ‖z ω + r ω‖ ^ p ∂μ) ≤ 4 * C * S) ∧
    (Integrable (fun ω ↦ ‖z ω + r ω + s ω‖ ^ p) μ ∧
      (∫ ω, ‖z ω + r ω + s ω‖ ^ p ∂μ) ≤ 10 * C * S) := by
  have hp₀ : 0 ≤ p := by linarith
  have hγp : γ ^ (p / 2) ≤ 1 := Real.rpow_le_one hγ.le hγ₁ (by positivity)
  have hrel : C * γ ^ (p / 2) * S ≤ C * S := by
    calc
      _ ≤ C * 1 * S := by gcongr
      _ = _ := by rw [mul_one]
  have hs_pow : ∀ᵐ ω ∂μ, ‖s ω‖ ^ p ≤ (η ω : ℝ) ^ p * (σ ω : ℝ) ^ p := by
    filter_upwards [hs_bound] with ω hω
    rw [← Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hω hp₀
  have hsI : Integrable (fun ω ↦ ‖s ω‖ ^ p) μ := hE.1.mono'
    ((Real.continuous_rpow_const hp₀).comp continuous_norm |>.comp_aestronglyMeasurable hs) (by
      filter_upwards [hs_pow] with ω hω
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
  have hsB := (integral_mono_ae hsI hE.1 hs_pow).trans (hE.2.trans hrel)
  obtain ⟨hζ, hζB⟩ := step_add_norm_moment hp hp₂ hz hr hZ.1 hR.1
  obtain ⟨hX, hXB⟩ := step_add_norm_moment hp hp₂ (hz.add hr) hs hζ hsI
  have hrB := hR.2.trans hrel
  have hζ' : (∫ ω, ‖z ω + r ω‖ ^ p ∂μ) ≤ 4 * C * S := by
    linarith only [hζB, hZ.2, hrB]
  change (∫ ω, ‖z ω + r ω + s ω‖ ^ p ∂μ) ≤
    2 * ((∫ ω, ‖z ω + r ω‖ ^ p ∂μ) + ∫ ω, ‖s ω‖ ^ p ∂μ) at hXB
  exact ⟨⟨hζ, hζ'⟩, ⟨hX, by linarith only [hXB, hζ', hsB]⟩⟩

/-- Weighted Cauchy–Schwarz on the exceptional event. The restricted base
moment carries the event probability, and the unrestricted multiplier moment
has order 2p. -/
theorem step_tail_moment_of_relative_bounds {p γ C S δ : ℝ} (hp : 1 ≤ p)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hS : 0 ≤ S) (hδ : 0 ≤ δ)
    {B : Set Ω} (hB : MeasurableSet B) {η σ : Ω → ℝ≥0}
    (hη : Measurable η) (hσ : Measurable σ)
    (hE : IntegrableOn (fun ω ↦ (η ω : ℝ) ^ p) B μ ∧
      (∫ ω in B, (η ω : ℝ) ^ p ∂μ) ≤ C * δ * S)
    (hMultiplier : Integrable (fun ω ↦ (η ω : ℝ) ^ p * (σ ω : ℝ) ^ (2 * p)) μ ∧
      (∫ ω, (η ω : ℝ) ^ p * (σ ω : ℝ) ^ (2 * p) ∂μ) ≤ C * γ ^ p * S) :
    IntegrableOn (fun ω ↦ (η ω : ℝ) ^ p * (σ ω : ℝ) ^ p) B μ ∧
      (∫ ω in B, (η ω : ℝ) ^ p * (σ ω : ℝ) ^ p ∂μ) ≤
        C * δ ^ ((1 : ℝ) / 2) * γ ^ (p / 2) * S := by
  classical
  let a := B.indicator (fun _ : Ω ↦ (1 : ℝ≥0))
  let b (ω : Ω) : ℝ≥0 := σ ω ^ p
  let weight (ω : Ω) : ℝ≥0 := η ω ^ p
  have hp₀ : 0 ≤ p := by linarith
  have hσp : Measurable b := (NNReal.continuous_rpow_const hp₀).measurable.comp hσ
  have hηp : Measurable weight := (NNReal.continuous_rpow_const hp₀).measurable.comp hη
  have ha (ω : Ω) : (a ω : ℝ) ^ (2 : ℝ) * (weight ω : ℝ) =
      B.indicator (fun y ↦ (η y : ℝ) ^ p) ω := by
    by_cases h : ω ∈ B <;> simp [a, weight, h]
  have hb (ω : Ω) : (b ω : ℝ) ^ (2 : ℝ) * (weight ω : ℝ) =
      (η ω : ℝ) ^ p * (σ ω : ℝ) ^ (2 * p) := by
    dsimp only [b, weight]
    rw [NNReal.coe_rpow, NNReal.coe_rpow, ← Real.rpow_mul (NNReal.coe_nonneg _), mul_comm p, mul_comm]
  have hprod (ω : Ω) : (a ω : ℝ) * (b ω : ℝ) * (weight ω : ℝ) =
      B.indicator (fun y ↦ (η y : ℝ) ^ p * (σ y : ℝ) ^ p) ω := by
    by_cases h : ω ∈ B <;> simp [a, b, weight, h, mul_comm]
  have h := step_weighted_holder (μ := μ) (p := 2) (a := a) (by norm_num)
    (measurable_const.indicator hB) hσp hηp
    (by simpa only [ha, integrable_indicator_iff hB] using hE.1)
    (by simpa only [hb] using hMultiplier.1)
  have he : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [he, Real.rpow_one, ha, hb, hprod, integrable_indicator_iff hB, integral_indicator hB] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hE₀ : 0 ≤ ∫ ω in B, (η ω : ℝ) ^ p ∂μ := integral_nonneg fun _ ↦ by positivity
  have hMultiplier₀ : 0 ≤ ∫ ω, (η ω : ℝ) ^ p * (σ ω : ℝ) ^ (2 * p) ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  calc
    _ ≤ (C * δ * S) ^ ((1 : ℝ) / 2) * (C * γ ^ p * S) ^ ((1 : ℝ) / 2) := by
      gcongr
      · exact hE.2
      · exact hMultiplier.2
    _ = _ := by
      rw [mul_right_comm C δ S, mul_right_comm C (γ ^ p) S,
        Real.mul_rpow (mul_nonneg hC hS) hδ, Real.mul_rpow (mul_nonneg hC hS) (by positivity),
        mul_mul_mul_comm, ← Real.rpow_add' (mul_nonneg hC hS) (by norm_num),
        add_halves, Real.rpow_one, ← Real.rpow_mul hγ.le, mul_one_div]
      ring

end AnomalousScaling.Step
