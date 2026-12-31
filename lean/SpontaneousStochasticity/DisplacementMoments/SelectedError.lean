module

public import Algsuperdiff.Section5.Support.ConfinementScaleMinimality
import Algsuperdiff.Section5.Support.ConfinementScaleRandomMoments

/-! # The coefficient error at the confinement index -/

public section

namespace SpontaneousStochasticity.DisplacementMoments

open Algsuperdiff.Section5.Support MeasureTheory
open scoped ENNReal

/-- The selected error estimate of ABK (5.58) on the original shell measure.
The selector and the coefficient error may be dependent. -/
theorem confinement_selected_error_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S E : ℤ → Ω → ℝ}
    (hS : ∀ k, Measurable (S k)) (hS0 : ∀ k j, 0 ≤ S k j)
    (hE : ∀ k, Measurable (E k))
    {L : ℝ} (hL : 0 < L)
    (hm : ∀ᵐ j ∂μ, IsConfinementScale (fun n => widenedScale (fun k => S k j) n)
      L (confinementScale S L j))
    {C B gamma q : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B) (hq : 1 ≤ q)
    (hSmom : ∀ k, (∫⁻ j, ENNReal.ofReal (S k j) ^ (2 * q) ∂μ) ≤
      ENNReal.ofReal C ^ (2 * q))
    (hEmom : ∀ k, (∫⁻ j, ENNReal.ofReal (E k j) ^ (2 * q) ∂μ) ^ (2 * q)⁻¹ ≤
      ENNReal.ofReal (B * (Real.sqrt (2 * q) + Real.sqrt |Real.log gamma|) *
        Real.sqrt gamma * |Real.log gamma| ^ (3 : ℕ))) :
    let Λ := 1 + |Real.log gamma|
    (∫⁻ j, ENNReal.ofReal (E (confinementScale S L j) j) ^ q ∂μ) ^ q⁻¹ ≤
      ENNReal.ofReal (81 * C * B * (Real.sqrt q + Real.sqrt Λ) * Real.sqrt gamma * Λ ^ (3 : ℕ)) := by
  intro Λ
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq2 : 0 < 2 * q := by positivity
  let D := B * (Real.sqrt (2 * q) + Real.sqrt |Real.log gamma|) *
    Real.sqrt gamma * |Real.log gamma| ^ (3 : ℕ)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hEm (k : ℤ) := (ENNReal.rpow_inv_le_iff hq2).mp (hEmom k)
  have hsel := lintegral_atConfinementScale_rpow_le μ hS hS0 hL
    (measurable_confinementScale hS L) hm hC hq hSmom hE hD hEm
  refine ((ENNReal.rpow_inv_le_iff hq0).mpr hsel).trans (ENNReal.ofReal_le_ofReal ?_)
  have hlog : |Real.log gamma| ≤ Λ := le_add_of_nonneg_left zero_le_one
  have hsqrt : Real.sqrt (2 * q) ≤ 2 * Real.sqrt q := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg q)
  have hadd : Real.sqrt (2 * q) + Real.sqrt |Real.log gamma| ≤
      2 * (Real.sqrt q + Real.sqrt Λ) := by
    have hs := Real.sqrt_le_sqrt hlog
    have h := Real.sqrt_nonneg Λ
    linarith only [hsqrt, hs, h]
  calc
    81 / 2 * C * D ≤ 81 / 2 * C *
        (B * (2 * (Real.sqrt q + Real.sqrt Λ)) * Real.sqrt gamma * Λ ^ (3 : ℕ)) := by
      have h := mul_le_mul_of_nonneg_left hadd hB
      have h' := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg gamma)
      have hd := mul_le_mul h' (pow_le_pow_left₀ (abs_nonneg _) hlog 3)
        (pow_nonneg (abs_nonneg _) 3) (by positivity)
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

end SpontaneousStochasticity.DisplacementMoments
