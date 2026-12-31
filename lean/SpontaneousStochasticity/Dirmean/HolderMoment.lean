module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The order-16/3 moment of a Hölder prefactor times local energy -/

public section

namespace SpontaneousStochasticity.Dirmean

open MeasureTheory
open scoped ENNReal

/-- An order-sixteen prefactor and an order-eight energy majorant give the
required order-16/3 Hölder moment. -/
theorem dirichlet_holder_moment_of_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R N : Ω → ℝ≥0∞} {Y : Ω → ℝ} {C B : ℝ} (hC : 0 ≤ C)
    (hRm : AEMeasurable R μ) (hYm : AEStronglyMeasurable Y μ)
    (hR : (∫⁻ ω, (R ω) ^ (16 : ℕ) ∂μ) ≤ ENNReal.ofReal C)
    (hY : eLpNorm Y 8 μ ≤ ENNReal.ofReal B)
    (hN : ∀ᵐ ω ∂μ, N ω ≤ R ω * ENNReal.ofReal (Y ω)) :
    (∫⁻ ω, (N ω) ^ (16 / 3 : ℝ) ∂μ) ^ (3 / 16 : ℝ) ≤
      ENNReal.ofReal (C ^ (1 / 16 : ℝ) * B) := by
  let J := fun ω => ‖Y ω‖ₑ
  have hJ : AEMeasurable J μ := by
    have he : J = fun ω => ENNReal.ofReal ‖Y ω‖ :=
      funext fun ω => by rw [Real.norm_eq_abs]; exact Real.enorm_eq_ofReal_abs _
    rw [he]
    exact ENNReal.measurable_ofReal.comp_aemeasurable hYm.norm.aemeasurable
  have hdom : ∀ᵐ ω ∂μ, N ω ^ (16 / 3 : ℝ) ≤
      R ω ^ (16 / 3 : ℝ) * J ω ^ (16 / 3 : ℝ) := by
    filter_upwards [hN] with ω hω
    have hj : ENNReal.ofReal (Y ω) ≤ J ω := by
      change ENNReal.ofReal (Y ω) ≤ ‖Y ω‖ₑ
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 16 / 3)]
    exact ENNReal.rpow_le_rpow (hω.trans (mul_le_mul_right hj _)) (by norm_num)
  have hc : (3 : ℝ).HolderConjugate (3 / 2) := by
    norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
    (hRm.pow_const (16 / 3 : ℝ)) (hJ.pow_const (16 / 3 : ℝ))
  have hrw (x : ℝ≥0∞) : (x ^ (16 / 3 : ℝ)) ^ (3 : ℝ) = x ^ (16 : ℕ) := by
    rw [← ENNReal.rpow_mul, show (16 / 3 : ℝ) * 3 = 16 by norm_num,
      show (16 : ℝ) = (16 : ℕ) from rfl, ENNReal.rpow_natCast]
  have hyw (x : ℝ≥0∞) : (x ^ (16 / 3 : ℝ)) ^ (3 / 2 : ℝ) = x ^ (8 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hnorm := eLpNorm_eq_lintegral_rpow_enorm_toReal (f := Y) (μ := μ) (p := 8)
    (by norm_num) (by norm_num) hYm
  rw [ENNReal.toReal_ofNat] at hnorm
  simp only [Pi.mul_apply, hrw, hyw] at h
  have hpos : (0 : ℝ) ≤ 3 / 16 := by norm_num
  calc
    _ ≤ ((∫⁻ ω, R ω ^ (16 : ℕ) ∂μ) ^ (1 / 3 : ℝ) *
        (∫⁻ ω, J ω ^ (8 : ℝ) ∂μ) ^ (1 / (3 / 2) : ℝ)) ^ (3 / 16 : ℝ) :=
      ENNReal.rpow_le_rpow ((lintegral_mono_ae hdom).trans h) hpos
    _ = (∫⁻ ω, R ω ^ (16 : ℕ) ∂μ) ^ (1 / 16 : ℝ) *
        (∫⁻ ω, J ω ^ (8 : ℝ) ∂μ) ^ (1 / 8 : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpos, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ ENNReal.ofReal (C ^ (1 / 16 : ℝ) * B) := by
      rw [← hnorm, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hC (by norm_num)]
      exact mul_le_mul' (ENNReal.rpow_le_rpow hR (by norm_num)) hY

/-- Finiteness of the sixteenth moment supplies the full event of finite
Hölder prefactors. -/
theorem ae_dirichlet_holder_prefactor_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → ℝ≥0∞} (hRm : AEMeasurable R μ) {C : ℝ}
    (hR : (∫⁻ ω, (R ω) ^ (16 : ℕ) ∂μ) ≤ ENNReal.ofReal C) :
    ∀ᵐ ω ∂μ, R ω < ⊤ := by
  have hpow := ae_lt_top' (hRm.pow_const (16 : ℕ)) (hR.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hpow] with ω hw
  by_contra! h
  rw [top_le_iff.mp h, ENNReal.top_pow (by decide : (16 : ℕ) ≠ 0)] at hw
  exact lt_irrefl _ hw

end SpontaneousStochasticity.Dirmean
