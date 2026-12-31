module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import SpontaneousStochasticity.Threshold.Moments

/-! # Gaussian-order moments by layer cake on the squared displacement -/

public section

namespace SpontaneousStochasticity.AnnealedMoments

open MeasureTheory Set
open scoped ENNReal

private theorem weighted_exp_tail_integral {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    ENNReal.ofReal p * (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (p - 1) * Real.exp (-(a * u)))) =
      ENNReal.ofReal ((1 / a) ^ p * Real.Gamma (p + 1)) := by
  have hint : IntegrableOn (fun u : ℝ => u ^ (p - 1) * Real.exp (-(a * u))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith only [hp] : -1 < p - 1)
        (show (0 : ℝ) < 1 by norm_num) ha)
  rw [← ofReal_integral_eq_lintegral_ofReal hint ?_,
    ← ENNReal.ofReal_mul hp.le, Real.integral_rpow_mul_exp_neg_mul_Ioi hp ha,
    Real.Gamma_add_one hp.ne']
  · congr 1
    ring
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_nonneg _)

private theorem lintegral_rpow_le_of_split_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {a K p : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hp : 0 < p)
    {g : Ω → ℝ} (hg : Measurable g) (hg0 : ∀ w, 0 ≤ g w)
    (htail : ∀ u > 0, μ {w | u < g w} ≤
      ENNReal.ofReal (K * Real.exp (-(a * u))) + ENNReal.ofReal (Real.exp (-(a * u)))) :
    let G := ENNReal.ofReal ((1 / a) ^ p * Real.Gamma (p + 1))
    (∫⁻ w, ENNReal.ofReal (g w ^ p) ∂μ) ≤ ENNReal.ofReal K * G + G := by
  dsimp only
  let W (u : ℝ) := ENNReal.ofReal (u ^ (p - 1) * Real.exp (-(a * u)))
  have hW : Measurable W :=
    ((measurable_id.pow_const _).mul ((measurable_id.const_mul a).neg.exp)).ennreal_ofReal
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hg0) hg.aemeasurable hp]
  calc
    _ ≤ ENNReal.ofReal p * ∫⁻ u in Ioi (0 : ℝ), (ENNReal.ofReal K * W u + W u) := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
      have hu0 : 0 < u := hu
      have hnonneg : 0 ≤ u ^ (p - 1) := Real.rpow_nonneg hu0.le _
      calc
        _ ≤ ENNReal.ofReal (u ^ (p - 1)) *
            (ENNReal.ofReal (K * Real.exp (-(a * u))) + ENNReal.ofReal (Real.exp (-(a * u)))) := by
          rw [mul_comm (μ {w | u < g w})]
          exact mul_le_mul_right (htail u hu0) _
        _ = _ := by
          have hWu : W u = ENNReal.ofReal (u ^ (p - 1)) * ENNReal.ofReal (Real.exp (-(a * u))) :=
            ENNReal.ofReal_mul hnonneg
          rw [mul_add, ENNReal.ofReal_mul hK, hWu,
            mul_left_comm (ENNReal.ofReal (u ^ (p - 1))) (ENNReal.ofReal K)]
    _ = _ := by
      have hWK : Measurable (fun u => ENNReal.ofReal K * W u) := measurable_const.mul hW
      rw [lintegral_add_left hWK, lintegral_const_mul _ hW, mul_add,
        mul_left_comm (ENNReal.ofReal p) (ENNReal.ofReal K)]
      exact congrArg (fun v => ENNReal.ofReal K * v + v) (weighted_exp_tail_integral hp ha)

private theorem eLpNorm_sq_le_of_split_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {a K p : ℝ} (ha : 0 < a) (hK : 0 < K) (hp : 1 ≤ p)
    {g : Ω → ℝ} (hg : Measurable g) (hg0 : ∀ w, 0 ≤ g w)
    (htail : ∀ u ≥ 1, μ {w | u < g w} ≤
      ENNReal.ofReal (K * Real.exp (-(a * u))) + ENNReal.ofReal (Real.exp (-(a * u)))) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ((1 + 4 * (K + 1) / a) * p) := by
  let Y : Ω → ℝ := fun w => max (g w - 1) 0
  have hY : Measurable Y := (hg.sub_const 1).max measurable_const
  have hY0 (w : Ω) : 0 ≤ Y w := le_max_right _ _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hYtail (u : ℝ) (hu : 0 < u) : μ {w | u < Y w} ≤
      ENNReal.ofReal (K * Real.exp (-(a * u))) + ENNReal.ofReal (Real.exp (-(a * u))) := by
    have he : {w | u < Y w} = {w | u + 1 < g w} := by
      ext w
      change u < max (g w - 1) 0 ↔ u + 1 < g w
      rw [lt_max_iff, or_iff_left hu.not_gt, lt_sub_iff_add_lt]
    rw [he]
    have hExp : Real.exp (-(a * (u + 1))) ≤ Real.exp (-(a * u)) :=
      Real.exp_le_exp.mpr (by rw [mul_add, mul_one]; linarith only [ha])
    exact (htail _ (by linarith only [hu])).trans (add_le_add
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hExp hK.le)) (ENNReal.ofReal_le_ofReal hExp))
  have hYmoment := lintegral_rpow_le_of_split_exp_tail μ ha hK.le hp0 hY hY0 hYtail
  let D := 4 * (K + 1) / a
  have hD : 0 < D := by dsimp only [D]; positivity
  have hYnorm : eLpNorm Y (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (D * p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hY.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, one_div, ENNReal.rpow_inv_le_iff hp0]
    have he (w : Ω) : ‖Y w‖ₑ ^ p = ENNReal.ofReal (Y w ^ p) := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hY0 w), ENNReal.ofReal_rpow_of_nonneg (hY0 w) hp0.le]
    simp_rw [he]
    refine hYmoment.trans ?_
    let G := ENNReal.ofReal ((1 / a) ^ p * Real.Gamma (p + 1))
    change ENNReal.ofReal K * G + G ≤ _
    rw [show ENNReal.ofReal K * G + G = ENNReal.ofReal (K + 1) * G by
      rw [ENNReal.ofReal_add hK.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]]
    dsimp only [G]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ D * p) hp0.le,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ K + 1)]
    apply ENNReal.ofReal_le_ofReal
    have hGamma := Threshold.exit_gamma_le_linear_pow hp
    have hKpow : K + 1 ≤ (K + 1) ^ p := by
      nth_rw 1 [← Real.rpow_one (K + 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hK]) hp
    calc
      _ ≤ (K + 1) ^ p * ((1 / a) ^ p * (4 * p) ^ p) :=
        mul_le_mul hKpow (mul_le_mul_of_nonneg_left hGamma (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.mul_rpow (by positivity : 0 ≤ 1 / a) (by positivity : 0 ≤ 4 * p),
          ← Real.mul_rpow (by positivity : 0 ≤ K + 1) (by positivity : 0 ≤ 1 / a * (4 * p))]
        congr 1
        dsimp only [D]
        ring
  calc
    _ ≤ eLpNorm ((fun _ : Ω => (1 : ℝ)) + Y) (ENNReal.ofReal p) μ := by
      apply eLpNorm_mono hg.aestronglyMeasurable
      intro w
      rw [Pi.add_apply, Real.norm_of_nonneg (hg0 w), Real.norm_of_nonneg (by positivity)]
      have h := le_max_left (g w - 1) 0
      change g w ≤ 1 + max (g w - 1) 0
      linarith only [h]
    _ ≤ eLpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal p) μ + eLpNorm Y (ENNReal.ofReal p) μ :=
      eLpNorm_add_le hp1
    _ ≤ _ := by
      rw [eLpNorm_const 1 (ENNReal.ofReal_ne_zero_iff.mpr hp0) (NeZero.ne μ),
        measure_univ, ENNReal.one_rpow, mul_one, enorm_one, ← ENNReal.ofReal_one]
      refine (add_le_add_right hYnorm _).trans ?_
      rw [← ENNReal.ofReal_add zero_le_one (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change 1 + D * p ≤ (1 + D) * p
      linarith only [hp]

/-- An exponential tail for the square gives a square-root bound at every
real moment order `2 * p` with `p ≥ 1`. -/
theorem moment_root_le_of_sq_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {a K : ℝ} (ha : 0 < a) (hK : 0 < K) :
    let B := Real.sqrt (1 + 4 * (K + 1) / a)
    ∀ {f : Ω → ℝ}, Measurable f → (∀ w, 0 ≤ f w) → ∀ {R : ℝ}, 0 < R →
        (∀ u ≥ 1, μ {w | u < (f w / R) ^ (2 : ℕ)} ≤
          ENNReal.ofReal (K * Real.exp (-(a * u))) + ENNReal.ofReal (Real.exp (-(a * u)))) →
        ∀ p : ℝ, 1 ≤ p →
          (∫⁻ w, ENNReal.ofReal (f w ^ (2 * p)) ∂μ) ^ (1 / (2 * p)) ≤
            ENNReal.ofReal (B * Real.sqrt p * R) := by
  dsimp only
  let M := 1 + 4 * (K + 1) / a
  have hM : 0 < M := by dsimp only [M]; positivity
  intro f hf hf0 R hR htail p hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let g := fun w => (f w / R) ^ (2 : ℕ)
  have hg : Measurable g := (hf.div_const R).pow_const 2
  have hLp' := eLpNorm_sq_le_of_split_tail μ ha hK hp hg (fun w => sq_nonneg (f w / R)) htail
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at hLp'
  have he (w : Ω) : ‖g w‖ₑ ^ p = ENNReal.ofReal (g w ^ p) := by
    have hw : 0 ≤ g w := sq_nonneg _
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hw, ENNReal.ofReal_rpow_of_nonneg hw hp0.le]
  simp_rw [he] at hLp'
  have hgMoment : (∫⁻ w, ENNReal.ofReal (g w ^ p) ∂μ) ≤
      ENNReal.ofReal (M * p) ^ p :=
    (ENNReal.rpow_inv_le_iff hp0).1 (by simpa only [one_div] using hLp')
  have hfscale (w : Ω) : f w ^ (2 * p) = (R ^ (2 * p)) * (g w ^ p) := by
    have hdiv : 0 ≤ f w / R := div_nonneg (hf0 w) hR.le
    change f w ^ (2 * p) = R ^ (2 * p) * ((f w / R) ^ (2 : ℕ) : ℝ) ^ p
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hdiv,
      ← Real.mul_rpow hR.le hdiv, mul_comm R, div_mul_cancel₀ _ hR.ne']
  have ht : 0 < 2 * p := by positivity
  rw [one_div, ENNReal.rpow_inv_le_iff ht]
  calc
    _ = ENNReal.ofReal (R ^ (2 * p)) * ∫⁻ w, ENNReal.ofReal (g w ^ p) ∂μ := by
      simp_rw [hfscale, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
      rw [lintegral_const_mul _ (hg.pow_const _).ennreal_ofReal]
    _ ≤ ENNReal.ofReal (R ^ (2 * p)) * ENNReal.ofReal (M * p) ^ p :=
      mul_le_mul_right hgMoment _
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ M * p) hp0.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ Real.sqrt M * Real.sqrt p * R) ht.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
      congr 1
      rw [Real.mul_rpow (by positivity) hR.le, mul_comm (R ^ (2 * p)),
        Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hM.le, ← Real.rpow_mul hp0.le,
        show (1 / 2 : ℝ) * (2 * p) = p by ring, ← Real.mul_rpow hM.le hp0.le]

end SpontaneousStochasticity.AnnealedMoments
