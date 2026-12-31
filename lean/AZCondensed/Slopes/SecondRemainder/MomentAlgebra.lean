module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Maximal.Order.Small

/-! Hölder and the small-parameter estimate for the restriction moment. -/

public section

open MeasureTheory
open scoped ENNReal

namespace AZCondensed.Slopes

private theorem lintegral_cauchy_schwarz_of_measurable_left
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ≥0∞} (hX : Measurable X) (hfin : ∀ ω, X ω ≠ ⊤) :
    (∫⁻ ω, X ω * Y ω ∂μ) ≤
      (∫⁻ ω, X ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ ω, Y ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  obtain ⟨F, hF, hle, hmean⟩ := exists_measurable_le_lintegral_eq μ (fun ω ↦ X ω * Y ω)
  let G : Ω → ℝ≥0∞ := fun ω ↦ F ω / X ω
  have hG : Measurable G := hF.div hX
  have hGY (ω : Ω) : G ω ≤ Y ω := by
    by_cases hz : X ω = 0
    · have hzero : F ω = 0 := by simpa only [hz, zero_mul, nonpos_iff_eq_zero] using hle ω
      simp only [G, hzero, ENNReal.zero_div, zero_le]
    · refine (ENNReal.div_le_iff hz (hfin ω)).2 ?_
      simpa only [mul_comm] using hle ω
  have hFG (ω : Ω) : X ω * G ω = F ω := by
    by_cases hz : X ω = 0
    · have hzero : F ω = 0 := by simpa only [hz, zero_mul, nonpos_iff_eq_zero] using hle ω
      rw [hz, zero_mul, hzero]
    · change X ω * (F ω / X ω) = F ω
      rw [mul_comm, ENNReal.div_mul_cancel hz (hfin ω)]
  calc
    _ = ∫⁻ ω, X ω * G ω ∂μ := by simp only [hFG, hmean]
    _ ≤ (∫⁻ ω, X ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, G ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hX.aemeasurable hG.aemeasurable
    _ ≤ _ := by
      exact mul_le_mul_right (ENNReal.rpow_le_rpow
        (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hGY ω) (by norm_num)) (by norm_num)) _

theorem pair_rootMoment_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) {A : ℝ≥0∞} (hA : A ≠ ⊤) {X Y Z : Ω → ℝ≥0∞}
    (hX : Measurable X) (hfin : ∀ ω, X ω ≠ ⊤)
    (h : ∀ᵐ ω ∂μ, Z ω ≤ A * X ω * Y ω) :
    (∫⁻ ω, Z ω ^ p ∂μ) ^ (1 / p) ≤
      A * (∫⁻ ω, X ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
        (∫⁻ ω, Y ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) := by
  have hp' : 0 ≤ 1 / p := by positivity
  have hc := lintegral_cauchy_schwarz_of_measurable_left (μ := μ)
    (X := fun ω ↦ X ω ^ p) (Y := fun ω ↦ Y ω ^ p) (hX.pow_const p)
    (fun ω ↦ ENNReal.rpow_ne_top_of_nonneg hp.le (hfin ω))
  simp only [← ENNReal.rpow_mul, mul_comm p 2] at hc
  calc
    _ ≤ (∫⁻ ω, (A * X ω * Y ω) ^ p ∂μ) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun ω hω ↦ ENNReal.rpow_le_rpow hω hp.le)) hp'
    _ = A * (∫⁻ ω, X ω ^ p * Y ω ^ p ∂μ) ^ (1 / p) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_assoc]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hA),
        ENNReal.mul_rpow_of_nonneg _ _ hp', one_div, ENNReal.rpow_rpow_inv hp.ne']
    _ ≤ _ := by
      rw [mul_assoc]
      refine mul_le_mul_right ((ENNReal.rpow_le_rpow hc hp').trans_eq ?_) _
      have he : (1 / 2 : ℝ) * (1 / p) = 1 / (2 * p) := by ring
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, he]

theorem secondRemainder_restriction_factors {C : ℝ} (hC : 0 < C) (J : ℕ) (hJ : 64 ≤ J) :
    ∃ γ₀ > 0, ∀ γ p : ℝ, 0 < γ → γ ≤ min γ₀ (1 / 4) → 2 ≤ p →
      p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ l : ℝ, l ≤ 3 * (J : ℝ) * (blockLength γ : ℝ) →
        (3 : ℝ) ^ (-(J : ℝ) * (blockLength γ : ℝ) / 4) + 2 * Real.sqrt (p * γ)
            ≤ 3 * Real.sqrt (p * γ) ∧
        (3 : ℝ) ^ (C * Real.sqrt γ * l) ≤ 3 := by
  have hJ' : (64 : ℝ) ≤ J := by exact_mod_cast hJ
  let ε := (3 * C * (J : ℝ))⁻¹
  have hε : 0 < ε := inv_pos.2 (by positivity)
  obtain ⟨γ₀, hg₀, hsmall⟩ := Maximal.order_small_bounds ε hε
  refine ⟨γ₀, hg₀, ?_⟩
  intro γ p hγ hγ₀ hp hpmax l hl
  obtain ⟨hdecay, hsmall⟩ := hsmall γ hγ hγ₀ p hp hpmax
  have hγ₄ := hγ₀.trans (min_le_right _ _)
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast (show 0 < blockLength γ from Int.ceil_pos.2 (mul_pos (by norm_num)
      (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne)))
  have hpγ : γ ≤ p * γ := le_mul_of_one_le_left hγ.le (by linarith only [hp])
  have hsqrt := Real.sqrt_le_sqrt hpγ
  have hdecay' : (3 : ℝ) ^ (-(J : ℝ) * (blockLength γ : ℝ) / 4) ≤ Real.sqrt (p * γ) := by
    refine le_trans ?_ (hdecay.trans hsqrt)
    rw [← Real.rpow_intCast, Int.cast_neg]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    have h := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ J by linarith only [hJ']) (by positivity :
      0 ≤ (blockLength γ : ℝ))
    linarith only [h]
  refine ⟨by linarith only [hdecay'], ?_⟩
  have hpow : (blockLength γ : ℝ) ≤ (blockLength γ : ℝ) ^ 4 := by
    calc
      _ = (blockLength γ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (blockLength γ : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
      _ = _ := Real.rpow_ofNat _ _
  have hsmall' : (blockLength γ : ℝ) * Real.sqrt γ ≤ ε :=
    (mul_le_mul hpow hsqrt (Real.sqrt_nonneg _) (by positivity)).trans hsmall
  have he : C * Real.sqrt γ * l ≤ 1 := by
    calc
      _ ≤ C * Real.sqrt γ * (3 * (J : ℝ) * (blockLength γ : ℝ)) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (3 * C * (J : ℝ)) * ((blockLength γ : ℝ) * Real.sqrt γ) := by ring
      _ ≤ (3 * C * (J : ℝ)) * ε := mul_le_mul_of_nonneg_left hsmall' (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he

end AZCondensed.Slopes
