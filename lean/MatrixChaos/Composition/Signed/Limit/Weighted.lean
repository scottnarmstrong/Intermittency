module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The `L²` norm of an integral, by a weighted Cauchy-Schwarz inequality

`sections/07-pf-composition.tex:25`: "by Minkowski's integral inequality",
`‖∫ F(·, y) dy‖_{L²(P)} ≤ ∫ ‖F(·, y)‖_{L²(P)} dy`. We only need it with a polynomial weight, and
prove the following form for `‖F(·, y)‖²_{L²} ≤ C (1 + |y|)^{-2r}`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]

private theorem lintegral_sq_le_aux {α : Type*} [MeasurableSpace α] {μ : Measure α} {f a : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (ha : AEMeasurable a μ) (ha0 : ∀ y, a y ≠ 0) (hat : ∀ y, a y ≠ ⊤) :
    (∫⁻ y, f y ∂μ) ^ 2 ≤ (∫⁻ y, a y ∂μ) * ∫⁻ y, (a y)⁻¹ * f y ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun y => ((a y)⁻¹) ^ (1 / 2 : ℝ) * f y) (g := fun y => (a y) ^ (1 / 2 : ℝ))
    ((ha.inv.pow_const _).mul hf) (ha.pow_const _)
  have e1 : ∀ y, ((a y)⁻¹) ^ (1 / 2 : ℝ) * f y * (a y) ^ (1 / 2 : ℝ) = f y := fun y => by
    rw [mul_right_comm, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.inv_mul_cancel (ha0 y) (hat y)]
    simp
  have e2 : ∀ y, (((a y)⁻¹) ^ (1 / 2 : ℝ) * f y) ^ (2 : ℝ) = (a y)⁻¹ * f y ^ 2 := fun y => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have e3 : ∀ y, ((a y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a y := fun y => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, e1, e2, e3] at h
  calc (∫⁻ y, f y ∂μ) ^ 2 ≤ ((∫⁻ y, (a y)⁻¹ * f y ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ y, a y ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num [mul_comm]

/-- Weighted Cauchy-Schwarz for the square of the integral. -/
theorem lintegral_enorm_sq_integral_le {F : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Measurable (Function.uncurry F)) {a : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (ha : Measurable a) (ha0 : ∀ y, a y ≠ 0) (hat : ∀ y, a y ≠ ⊤) :
    ∫⁻ ω, ‖∫ y, F ω y‖ₑ ^ 2 ∂P ≤
      (∫⁻ y, a y) * ∫⁻ y, (a y)⁻¹ * ∫⁻ ω, ‖F ω y‖ₑ ^ 2 ∂P := by
  have hG : Measurable (Function.uncurry fun ω y => (a y)⁻¹ * ‖F ω y‖ₑ ^ 2) :=
    (ha.inv.comp measurable_snd).mul (hF.enorm.pow_const 2)
  calc ∫⁻ ω, ‖∫ y, F ω y‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (∫⁻ y, a y) * (∫⁻ y, (a y)⁻¹ * ‖F ω y‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
        exact lintegral_sq_le_aux (by fun_prop) ha.aemeasurable ha0 hat
    _ = (∫⁻ y, a y) * ∫⁻ ω, (∫⁻ y, (a y)⁻¹ * ‖F ω y‖ₑ ^ 2) ∂P := by
        have hm2 : Measurable fun ω => ∫⁻ y, (a y)⁻¹ * ‖F ω y‖ₑ ^ 2 := hG.lintegral_prod_right'
        rw [lintegral_const_mul _ hm2]
    _ = _ := by
        rw [lintegral_lintegral_swap hG.aemeasurable]
        congr 1
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul _ (by fun_prop)]

/-- The weight is integrable when `r > d`. -/
theorem lintegral_ofReal_one_add_norm_lt_top {r : ℝ} (hr : (d : ℝ) < r) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖y‖) ^ (-r)) < ⊤ := by
  have h : Integrable (fun y : EuclideanSpace ℝ (Fin d) => (1 + ‖y‖) ^ (-r)) :=
    integrable_one_add_norm (by simpa using hr)
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt h.2

/-- **`L²` bound of an integral.** If `E‖F(·, y)‖² ≤ C (1 + |y|)^{-2r}` with `r > d`, then
`E‖∫ F(·, y) dy‖² ≤ C (∫ (1 + |y|)^{-r} dy)²`. -/
theorem lintegral_enorm_sq_integral_le_of_weight {F : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Measurable (Function.uncurry F)) {r : ℝ} {C : ℝ≥0∞}
    (hb : ∀ y, ∫⁻ ω, ‖F ω y‖ₑ ^ 2 ∂P ≤ C * ENNReal.ofReal ((1 + ‖y‖) ^ (-r)) ^ 2) :
    ∫⁻ ω, ‖∫ y, F ω y‖ₑ ^ 2 ∂P ≤ C * (∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((1 + ‖y‖) ^ (-r))) ^ 2 := by
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal ((1 + ‖y‖) ^ (-r)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  refine (lintegral_enorm_sq_integral_le hF hm (fun y => ?_) (fun y => ENNReal.ofReal_ne_top)).trans ?_
  · simp [Real.rpow_pos_of_pos (by positivity : 0 < 1 + ‖y‖)]
  · have hpos : ∀ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖y‖) ^ (-r)) ≠ 0 := fun y => by
      simp [Real.rpow_pos_of_pos (by positivity : 0 < 1 + ‖y‖)]
    calc _ ≤ (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-r))) *
          ∫⁻ y, (ENNReal.ofReal ((1 + ‖y‖) ^ (-r)))⁻¹ * (C * ENNReal.ofReal ((1 + ‖y‖) ^ (-r)) ^ 2) := by
          gcongr with y
          exact hb y
      _ = _ := by
          have : ∀ y : EuclideanSpace ℝ (Fin d), (ENNReal.ofReal ((1 + ‖y‖) ^ (-r)))⁻¹ *
              (C * ENNReal.ofReal ((1 + ‖y‖) ^ (-r)) ^ 2) = C * ENNReal.ofReal ((1 + ‖y‖) ^ (-r)) := by
            intro y
            have h1 := ENNReal.inv_mul_cancel (hpos y) ENNReal.ofReal_ne_top
            calc _ = ((ENNReal.ofReal ((1 + ‖y‖) ^ (-r)))⁻¹ * ENNReal.ofReal ((1 + ‖y‖) ^ (-r))) *
                (C * ENNReal.ofReal ((1 + ‖y‖) ^ (-r))) := by ring
              _ = _ := by rw [h1, one_mul]
          simp only [this]
          rw [lintegral_const_mul _ hm]
          ring

end MatrixChaos
