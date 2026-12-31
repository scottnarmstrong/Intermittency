module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Common.SubGaussian.Cond.Law
import AnomalousScaling.Weighted.TreeBottom.CondHolder

/-!
# Conditional integration of the good-event remainder

Conditional Hölder and independence put the (L^8) norm of the
shell factor outside the conditional expectation in AZ 13:423.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- A fourth conditional moment of a product with an independent factor. -/
theorem oneShell_condNorm_product_le {Ω : Type*} {m G : MeasurableSpace Ω}
    {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ] (hG : G ≤ m)
    {X Y : Ω → ℝ≥0∞} (hX : Measurable[m] X) (hY : Measurable[m] Y)
    (hind : @Indep Ω G (MeasurableSpace.comap X inferInstance) m μ)
    (a : ℝ≥0∞) (E : Set Ω) :
    @foCondNorm Ω m G μ 4 (E.indicator fun ω ↦ a * (X ω * Y ω)) ≤ᵐ[μ]
      fun ω ↦ a * (@eLpNorm Ω ℝ≥0∞ _ _ m X 8 μ * @foCondNorm Ω m G μ 8 Y ω) := by
  let : MeasurableSpace Ω := m
  have hX4 := hX.pow_const (4 : ℝ)
  have hY4 := hY.pow_const (4 : ℝ)
  have hcond := Weighted.wtCondLExp_holder (μ := μ) hG hX4.aemeasurable hY4.aemeasurable
    Real.HolderConjugate.two_two
  have hconst := AnomalousScaling.SubGaussian.condLExp_comp_of_indep hG hX hind
    (f := fun z ↦ z.2 ^ (8 : ℝ)) (measurable_snd.pow_const (8 : ℝ))
  have hscale := @condLExp_smul Ω m G μ
    (fun ω ↦ X ω ^ (4 : ℝ) * Y ω ^ (4 : ℝ)) (hX4.mul hY4).aemeasurable (a ^ (4 : ℝ))
  have hmono : (E.indicator fun ω ↦ a * (X ω * Y ω)) ≤ᵐ[μ] fun ω ↦ a * (X ω * Y ω) :=
    ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) ω
  filter_upwards [hcond, hconst, hscale, foCondNorm_mono (G := G) (by norm_num : (0 : ℝ) ≤ 4) hmono]
    with ω hcond hconst hscale hmono
  refine hmono.trans ?_
  have hpow (z : ℝ≥0∞) : (z ^ (4 : ℝ)) ^ (2 : ℝ) = z ^ (8 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hpow' (z : ℝ≥0∞) : (z ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) = z ^ (1 / 8 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [hpow] at hcond
  have hnorm : eLpNorm X 8 μ = (∫⁻ z, X z ^ (8 : ℝ) ∂μ) ^ (1 / 8 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hX.aestronglyMeasurable, ENNReal.toReal_ofNat]
    simp only [enorm_eq_self]
  have hs : μ⁻[fun z ↦ a ^ (4 : ℝ) * (X z ^ (4 : ℝ) * Y z ^ (4 : ℝ)) | G] ω =
      a ^ (4 : ℝ) * μ⁻[fun z ↦ X z ^ (4 : ℝ) * Y z ^ (4 : ℝ) | G] ω := hscale
  have hc : μ⁻[fun z ↦ X z ^ (8 : ℝ) | G] ω = ∫⁻ z, X z ^ (8 : ℝ) ∂μ := hconst
  simp only [foCondNorm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), hs,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4),
    hnorm]
  rw [one_div, ENNReal.rpow_rpow_inv (by norm_num : (4 : ℝ) ≠ 0)]
  have hroot := ENNReal.rpow_le_rpow hcond (by norm_num : (0 : ℝ) ≤ 1 / 4)
  simp only [hc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4), hpow'] at hroot
  simpa only [one_div] using mul_le_mul_right hroot a

end AnomalousScaling.FirstOrder
