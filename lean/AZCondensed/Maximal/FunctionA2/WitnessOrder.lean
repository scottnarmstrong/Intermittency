module

public import AZCondensed.Frozen.Defs.blockLength
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import AZCondensed.Maximal.Basic.OrderRange
public import AZCondensed.Maximal.FunctionB.ForcedMoments
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Moment inequalities for the maximal-function estimates

The localized witness and the separated product use different moment orders.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AZCondensed.Maximal

/-- The localized witness has root moment at most two at all orders up to
a fixed multiple of the ladder order, as used in the proof of Proposition 6.3. -/
theorem localized_witness_ladder_moment (C K : ℝ) (hC : 0 < C) (hK : 1 ≤ K) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 4 →
      ∀ p : ℝ, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ q : ℝ, 1 ≤ q → q ≤ K * p →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ D : Ω → ℝ≥0∞, AEMeasurable D μ →
        (∫⁻ ω, D ω ^ (1 / (C * Real.sqrt γ)) ∂μ) ≤ 2 →
        (∫⁻ ω, D ω ^ q ∂μ) ^ (1 / q) ≤ 2 := by
  have he : ∀ᶠ γ : ℝ in 𝓝[>] 0, (K * C) ^ 2 ≤ (blockLength γ : ℝ) := by
    filter_upwards [tendsto_atBot.1 (Real.tendsto_logb_nhdsGT_zero
      (by norm_num : (1 : ℝ) < 3)) (-(4 / 3) * (K * C) ^ 2)] with γ hγ
    calc
      (K * C) ^ 2 ≤ (3 / 4 : ℝ) * (-Real.logb 3 γ) := by linarith only [hγ]
      _ ≤ (3 / 4 : ℝ) * |Real.logb 3 γ| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
      _ ≤ (blockLength γ : ℝ) := Int.le_ceil _
  obtain ⟨γ₀, hγ₀, he⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp he
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ hsmall hγ₄ p hp hpr q hq hqp Ω _ μ _ D hD hmoment
  have hKC : 0 < K * C := mul_pos (zero_lt_one.trans_le hK) hC
  have hh := he ⟨hγ, hsmall⟩
  have hhpos := (sq_pos_of_pos hKC).trans_le hh
  have hsqrt := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq hKC.le] at hsqrt
  have hr := (order_range_bounds hγ hγ₄ hp hpr).1
  rw [neg_div, Real.rpow_neg hhpos.le, ← Real.sqrt_eq_rpow] at hr
  have hprod : (p * Real.sqrt γ) * Real.sqrt (blockLength γ : ℝ) ≤ 1 :=
    (le_div_iff₀ (Real.sqrt_pos.2 hhpos)).1 (by simpa only [one_div] using hr)
  let s := 1 / (C * Real.sqrt γ)
  have hqs : q ≤ s := (le_div_iff₀ (mul_pos hC (Real.sqrt_pos.2 hγ))).2 (calc
    q * (C * Real.sqrt γ) ≤ K * p * (C * Real.sqrt γ) :=
      mul_le_mul_of_nonneg_right hqp (by positivity)
    _ = (p * Real.sqrt γ) * (K * C) := by ring
    _ ≤ (p * Real.sqrt γ) * Real.sqrt (blockLength γ : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ ≤ 1 := hprod)
  have hs : 1 ≤ s := hq.trans hqs
  refine (lintegralRootMoment_exponent_le hD (zero_lt_one.trans_le hq) hqs).trans ?_
  calc
    lintegralRootMoment μ s D ≤ (2 : ℝ≥0∞) ^ (1 / s) :=
      ENNReal.rpow_le_rpow hmoment (by positivity)
    _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_iff₀ (by positivity)).2 (by simpa using hs))
    _ = 2 := ENNReal.rpow_one _

/-- Interpolation between the root moments of orders `p` and `2p`. -/
theorem lintegral_four_thirds_interpolation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, f ω ^ (4 * p / 3) ∂μ) ^ (3 / (2 * p)) ≤
      (∫⁻ ω, f ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) * (∫⁻ ω, f ω ^ p ∂μ) ^ (1 / p) := by
  have hh := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (hf.pow_const (2 * p)).aemeasurable
    (hf.pow_const p).aemeasurable (show 0 ≤ (1 / 3 : ℝ) by norm_num)
    (show 0 ≤ (2 / 3 : ℝ) by norm_num) (by norm_num)
  have hr (c : ℝ≥0∞) : (c ^ (2 * p)) ^ (1 / 3 : ℝ) * (c ^ p) ^ (2 / 3 : ℝ) =
      c ^ (4 * p / 3) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity : 0 ≤ 2 * p * (1 / 3))
        (by positivity : 0 ≤ p * (2 / 3)),
      show 2 * p * (1 / 3) + p * (2 / 3) = 4 * p / 3 by ring]
  simp_rw [hr] at hh
  refine (ENNReal.rpow_le_rpow hh (by positivity : 0 ≤ 3 / (2 * p))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 3 : ℝ) * (3 / (2 * p)) = 1 / (2 * p) by field_simp,
    show (2 / 3 : ℝ) * (3 / (2 * p)) = 1 / p by field_simp]

/-- Hölder's inequality at orders `8p`, `8p`, and `4p/3`. -/
theorem lintegralRootMoment_mul_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g Z : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hZ : AEMeasurable Z μ) {p : ℝ} (hp : 0 < p) :
    lintegralRootMoment μ p (fun ω ↦ f ω * g ω * Z ω) ≤
      lintegralRootMoment μ (8 * p) f * lintegralRootMoment μ (8 * p) g *
        lintegralRootMoment μ (4 * p / 3) Z := by
  have hfg := lintegralRootMoment_mul_le hf hg
    (by positivity : 0 < 4 * p) (by positivity : 0 < 8 * p) (by positivity : 0 < 8 * p)
    (by field_simp; ring)
  exact (lintegralRootMoment_mul_le (hf.mul hg) hZ hp
    (by positivity : 0 < 4 * p) (by positivity : 0 < 4 * p / 3)
    (by field_simp; ring)).trans (mul_le_mul' hfg le_rfl)

end AZCondensed.Maximal
