module

public import SpontaneousStochasticity.Omit.LoadCoverDecay
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The annealed moment of the upper-shell forcing bound -/

public section

namespace SpontaneousStochasticity.Omit

open Interfaces.Omit MeasureTheory
open scoped ENNReal

/-- Finiteness of the power integral lets a nonnegative extended-valued
majorant be read as an actual real random variable. -/
theorem omission_cover_majorant_toReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → ℝ≥0∞} (hF : AEMeasurable F μ) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hbound : (∫⁻ ω, (F ω) ^ (24 : ℕ) ∂μ) ^ (1 / 24 : ℝ) ≤ K) :
    (∀ᵐ ω ∂μ, F ω < ⊤) ∧ MemLp (fun ω => (F ω).toReal) 24 μ ∧
      eLpNorm (fun ω => (F ω).toReal) 24 μ ≤ K := by
  have hI : (∫⁻ ω, F ω ^ (24 : ℕ) ∂μ) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.top_rpow_of_pos (by norm_num)] at hbound
    exact hK (top_unique hbound)
  have ha : ∀ᵐ ω ∂μ, F ω < ⊤ := by
    filter_upwards [ae_lt_top' (hF.pow_const (24 : ℕ)) hI] with ω hw
    by_contra ht
    rw [top_unique (le_of_not_gt ht), ENNReal.top_pow (by norm_num)] at hw
    exact (lt_irrefl _) hw
  have hm := hF.ennreal_toReal.aestronglyMeasurable
  have he : eLpNorm (fun ω => (F ω).toReal) 24 μ =
      (∫⁻ ω, (F ω) ^ (24 : ℕ) ∂μ) ^ (1 / 24 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm]
    norm_num only [ENNReal.toReal_ofNat]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ha] with ω hw
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw.ne]
    norm_num only [← ENNReal.rpow_natCast]
  rw [← he] at hbound
  exact ⟨ha, hbound.trans_lt hK.lt_top, hbound⟩

/-- Hölder in the sample variable pairs the order-24 derivative and cover
bounds to give the order-12 forcing scale of sections/05-contraction.tex:258–260. -/
theorem omission_load_majorant_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ) (Chom : ℝ) {eps gamma : ℝ} (heps : eps ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hg : 0 < gamma) (hg₁ : gamma ≤ 1) (m : ℤ)
    (hn : m ≤ m + omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉)
    {H M : Ω → ℝ} (hH : MemLp H 24 μ) (hM : MemLp M 24 μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let n₂ := m + omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉
    let h₀ := omissionLowerWidth d Chom eps gamma
    eLpNorm H 24 μ ≤ ENNReal.ofReal (A * Real.sqrt gamma * (3 : ℝ) ^ (n₂ + 2 - m - h₀)) →
    eLpNorm M 24 μ ≤ ENNReal.ofReal (B * ((3 : ℝ) ^ (d * (n₂ - m + 3).toNat)) ^ (1 / 24 : ℝ)) →
    MemLp (H * M) 12 μ ∧ eLpNorm (H * M) 12 μ ≤
      ENNReal.ofReal (A * B * (3 : ℝ) ^ ((d : ℝ) / 8) * eps * Real.sqrt gamma) := by
  intro n₂ h₀ hHnorm hMnorm
  let : ENNReal.HolderTriple 24 24 12 := by
    have hh : (24 : ℝ).HolderTriple 24 12 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using hh.ennrealOfReal
  have hb : eLpNorm (H * M) 12 μ ≤ eLpNorm H 24 μ * eLpNorm M 24 μ :=
    eLpNorm_smul_le_mul_eLpNorm hH.aestronglyMeasurable hM.aestronglyMeasurable
  refine ⟨hb.trans_lt (ENNReal.mul_lt_top hH.eLpNorm_lt_top hM.eLpNorm_lt_top), hb.trans ?_⟩
  apply (mul_le_mul' hHnorm hMnorm).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := omission_load_cover_decay d Chom heps hg hg₁ m hn
  calc
    _ = (A * B * Real.sqrt gamma) *
        ((3 : ℝ) ^ (n₂ + 2 - m - h₀) * ((3 : ℝ) ^ (d * (n₂ - m + 3).toNat)) ^ (1 / 24 : ℝ)) := by ring
    _ ≤ (A * B * Real.sqrt gamma) * ((3 : ℝ) ^ ((d : ℝ) / 8) * eps) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end SpontaneousStochasticity.Omit
