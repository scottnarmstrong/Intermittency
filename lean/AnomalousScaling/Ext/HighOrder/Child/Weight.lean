module

public import AnomalousScaling.Weighted.Weights.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Moments of the shell weight at a general order

The bound `‖Φ(ψ)‖_{L^m} ≤ 3` for the weight `Φ` of AZ §8 whose exponential has the coefficient
`c_Ψ = csg / 128`, from a Gaussian moment with another coefficient `csg₀ ≥ m c_Ψ`. The choice
`csg = csg₀`, `m = 8` is AZ Lemma 8.17(a), and `csg = 8 csg₀ / R`, `m = 2 R`, that is
`c_Ψ = csg₀ / (16 R)`, is the variant for fixed `R` of *Quenched intermittency*,
`sections/12-order.tex:65`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- The `L^m` norm of the weight `Φ`, when `m csg / 128 ≤ csg₀` and `C_Φ^{m p}` is paid for by the
Gaussian factor `exp (csg₀ θ₁²)`. -/
theorem eLpNorm_phiWeight_le_of_order {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {csg csg₀ θ₁ CΦ p m : ℝ} (hcsg : 0 ≤ csg) (hθ₁ : 0 ≤ θ₁) (hC : 0 ≤ CΦ) (hm : 2 ≤ m)
    (hcoef : m * (csg / 128) ≤ csg₀) (hRare : CΦ ^ (m * p) ≤ Real.exp (csg₀ * θ₁ ^ 2))
    {X : Ω → ℝ} (hXm : Measurable X) (hX : ∀ ω, 0 ≤ X ω)
    (hMoment : ∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * X ω ^ 2)) ∂μ ≤ 2) :
    eLpNorm (fun ω ↦ ENNReal.ofReal (phiWeight csg θ₁ CΦ p (X ω))) (ENNReal.ofReal m) μ ≤ 3 := by
  have hm₀ : 0 < m := zero_lt_two.trans_le hm
  have hcsg₀ : 0 ≤ csg₀ := le_trans (by positivity) hcoef
  have hC' : CΦ ^ p ≤ Real.exp (csg₀ * θ₁ ^ 2 / m) := by
    rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hC p) (Real.exp_nonneg _) hm₀,
      ← Real.rpow_mul hC, ← Real.exp_mul, div_mul_cancel₀ _ hm₀.ne', mul_comm p]
    exact hRare
  have hpoint (x : ℝ) (hx : 0 ≤ x) :
      phiWeight csg θ₁ CΦ p x ≤ 2 * Real.exp (csg₀ * x ^ 2 / m) := by
    unfold phiWeight psiWeight
    rw [two_mul]
    refine add_le_add (Real.exp_le_exp.2 ?_) ?_
    · calc
        _ ≤ csg / 128 * x ^ 2 := by
          gcongr
          exact max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
        _ ≤ csg₀ / m * x ^ 2 :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀' hm₀).2 hcoef) (sq_nonneg _)
        _ = _ := by ring
    · split_ifs with h
      · refine hC'.trans (Real.exp_le_exp.2 ?_)
        gcongr
      · positivity
  have hterm (ω : Ω) : ENNReal.ofReal (phiWeight csg θ₁ CΦ p (X ω)) ^ m ≤
      ENNReal.ofReal ((2 : ℝ) ^ m) * ENNReal.ofReal (Real.exp (csg₀ * X ω ^ 2)) := by
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hpoint _ (hX ω))) hm₀.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hm₀.le,
      Real.mul_rpow zero_le_two (Real.exp_nonneg _), ← Real.exp_mul, div_mul_cancel₀ _ hm₀.ne',
      ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
  have hmeas : Measurable fun ω ↦ ENNReal.ofReal (phiWeight csg θ₁ CΦ p (X ω)) :=
    ((measurable_phiWeight csg θ₁ CΦ p).comp hXm).ennreal_ofReal
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hm₀).ne' ENNReal.ofReal_ne_top
      hmeas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hm₀.le, one_div, ENNReal.rpow_inv_le_iff hm₀]
  simp only [enorm_eq_self]
  calc
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ m) * 2 := by
      refine (lintegral_mono hterm).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl hMoment
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ m) := by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ m := calc
        (2 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
      rw [Real.div_rpow (by norm_num) zero_le_two, le_div_iff₀ (by positivity)] at h
      exact (mul_comm _ _).trans_le h
    _ = _ := by rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hm₀.le, ENNReal.ofReal_ofNat]

/-- A bound of the norm of order `m ≥ 4` in the form of a fourth moment. -/
theorem lintegral_rpow_four_le_of_eLpNorm_le {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : Measurable f) {m : ℝ} (hm : 4 ≤ m)
    (h : eLpNorm f (ENNReal.ofReal m) μ ≤ 3) : ∫⁻ ω, f ω ^ (4 : ℝ) ∂μ ≤ 81 := by
  have h4 := (eLpNorm_le_eLpNorm_of_exponent_le (p := 4) (by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hm)).trans h
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
    ENNReal.rpow_inv_le_iff (by norm_num)] at h4
  simpa only [enorm_eq_self] using h4.trans_eq (by norm_num)

end AnomalousScaling.Weighted
