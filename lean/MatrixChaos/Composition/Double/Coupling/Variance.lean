module

public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
import MatrixChaos.Composition.Instance.Covariance
import MatrixChaos.Composition.Double.Coupling.KernelTaylor
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Variances of the jets of the increments of the composition noise

For `u ≤ u'` and `h = u' - u`, uniformly in the horizon (`sections/07-pf-composition.tex:58`):
`Var (ΔW_i(x)) ≤ |Q_ii(0)| e^{-2u} h`, `Var (∂_a ΔW_i(x)) ≤ C h` and
`Var (∂_a ΔW_i(x) - ∂_a ΔW_i(y)) ≤ C h e^{2u'} |x - y|²`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The variance of an increment at a point decays like `e^{-2u}`. -/
theorem IsCompNoise.integral_sq_increment_le (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    {u u' : ℝ≥0} (hu : u ≤ u') (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∫ ω, (W u' ω x i - W u ω x i) ^ 2 ∂P ≤
      |Q 0 i i| * (Real.exp (-2 * u) * ((u' - u : ℝ≥0) : ℝ)) := by
  have h := hW.integral_iteratedFDeriv_increment_mul hQ hu 0 0 i i x x (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j)
  simp only [iteratedFDeriv_zero_apply, sub_self, smul_zero, pow_zero, mul_one] at h
  simp only [pow_two]
  have h' : ∫ ω, ((W u' ω x).ofLp i - (W u ω x).ofLp i) * ((W u' ω x).ofLp i - (W u ω x).ofLp i) ∂P =
      ∫ r in (u : ℝ)..(u' : ℝ), Real.exp (-2 * r) * Q 0 i i := by
    simpa using h
  rw [h', NNReal.coe_sub hu]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (u : ℝ)) (b := (u' : ℝ))
    (f := fun r => Real.exp (-2 * r) * Q 0 i i) (C := Real.exp (-2 * u) * |Q 0 i i|) fun r hr => by
      rw [Set.uIoc_of_le (by exact_mod_cast hu)] at hr
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hr.1])) (abs_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hu)), Real.norm_eq_abs] at hb
  calc _ ≤ _ := le_abs_self _
    _ ≤ _ := hb
    _ = _ := by ring

/-- The covariance of two first-order jets of an increment, at two points. -/
private theorem couple_cov_one (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    {u u' : ℝ≥0} (hu : u ≤ u') (x y e : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∫ ω, iteratedFDeriv ℝ 1 (fun z => (W u' ω z - W u ω z) i) x (fun _ => e) *
      iteratedFDeriv ℝ 1 (fun z => (W u' ω z - W u ω z) i) y (fun _ => e) ∂P =
    -∫ r in (u : ℝ)..(u' : ℝ),
      fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i i) z e) (Real.exp r • (x - y)) e := by
  rw [hW.integral_iteratedFDeriv_increment_mul hQ hu 1 1 i i x y (fun _ => e) (fun _ => e),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [iteratedFDeriv_one_apply, pow_one]
  rw [show Real.exp (-2 * r) * Real.exp r * -Real.exp r = -1 by
    rw [mul_neg, ← Real.exp_add, ← Real.exp_add]; simp; ring]
  ring

/-- The variance of a first-order jet of an increment is at most a constant times its length. -/
theorem IsCompNoise.integral_sq_fderiv_increment_eq (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) {u u' : ℝ≥0} (hu : u ≤ u') (x e : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    ∫ ω, (iteratedFDeriv ℝ 1 (fun z => (W u' ω z - W u ω z) i) x (fun _ => e)) ^ 2 ∂P =
      -(fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i i) z e) 0 e * ((u' - u : ℝ≥0) : ℝ)) := by
  simp only [pow_two]
  rw [couple_cov_one hW hQ hu x x e i]
  simp [NNReal.coe_sub hu, mul_comm]

/-- The variance of the difference of a first-order jet at two points is quadratic in the distance,
with the factor `e^{2u'}` of the spatial scale of the noise at time `u'`. -/
theorem IsCompNoise.integral_sq_fderiv_increment_sub_le (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) {u u' : ℝ≥0} (hu : u ≤ u') (x y e : EuclideanSpace ℝ (Fin d))
    (i : Fin d) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ w, |fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i i) z e) w e -
      fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i i) z e) 0 e| ≤ L * ‖w‖ ^ 2) :
    ∫ ω, (iteratedFDeriv ℝ 1 (fun z => (W u' ω z - W u ω z) i) x (fun _ => e) -
        iteratedFDeriv ℝ 1 (fun z => (W u' ω z - W u ω z) i) y (fun _ => e)) ^ 2 ∂P ≤
      2 * L * (Real.exp (2 * u') * ‖x - y‖ ^ 2) * ((u' - u : ℝ≥0) : ℝ) := by
  set R : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w => fderiv ℝ (fun z => fderiv ℝ (fun z' => Q z' i i) z e) w e with hR
  let X (z : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
    iteratedFDeriv ℝ 1 (fun z' => (W u' ω z' - W u ω z') i) z (fun _ => e)
  have hmem (z : EuclideanSpace ℝ (Fin d)) : MemLp (X z) 2 P :=
    (hW.gaussian_iteratedFDeriv_increment u u' 1 i z (fun _ => e)).1.memLp_two
  have h2 (z : EuclideanSpace ℝ (Fin d)) : Integrable (fun ω => X z ω ^ 2) P :=
    (hmem z).integrable_sq
  have h12 : Integrable (fun ω => X x ω * X y ω) P := (hmem x).integrable_mul (hmem y)
  have hexp : ∫ ω, (X x ω - X y ω) ^ 2 ∂P =
      (∫ ω, X x ω ^ 2 ∂P) - 2 * (∫ ω, X x ω * X y ω ∂P) + ∫ ω, X y ω ^ 2 ∂P := by
    have e1 : (fun ω => (X x ω - X y ω) ^ 2) =
        fun ω => (X x ω ^ 2 - 2 * (X x ω * X y ω)) + X y ω ^ 2 := funext fun ω => by ring
    have i1 : Integrable (fun ω => X x ω ^ 2 - 2 * (X x ω * X y ω)) P :=
      (h2 x).sub (h12.const_mul 2)
    rw [e1, integral_add i1 (h2 y), integral_sub (h2 x) (h12.const_mul 2), integral_const_mul]
  rw [hexp, hW.integral_sq_fderiv_increment_eq hQ hu x e i,
    hW.integral_sq_fderiv_increment_eq hQ hu y e i, couple_cov_one hW hQ hu x y e i]
  have hc : Continuous R := hQ.continuous_second_deriv i i e
  have hint : IntervalIntegrable (fun r : ℝ => R (Real.exp r • (x - y))) volume (u : ℝ) (u' : ℝ) :=
    (hc.comp (Real.continuous_exp.smul continuous_const)).intervalIntegrable _ _
  have hsub : ∫ r in (u : ℝ)..(u' : ℝ), (R (Real.exp r • (x - y)) - R 0) =
      (∫ r in (u : ℝ)..(u' : ℝ), R (Real.exp r • (x - y))) - R 0 * ((u' : ℝ) - u) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const]
    simp [mul_comm]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (u : ℝ)) (b := (u' : ℝ))
    (f := fun r => R (Real.exp r • (x - y)) - R 0) (C := L * (Real.exp (2 * u') * ‖x - y‖ ^ 2))
    fun r hr => by
      rw [Set.uIoc_of_le (by exact_mod_cast hu)] at hr
      rw [Real.norm_eq_abs]
      refine (hL _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left ?_ hL0
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by push_cast; linarith [hr.2])) (by positivity)
  rw [hsub, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hu)), Real.norm_eq_abs] at hb
  have := (le_abs_self _).trans hb
  rw [NNReal.coe_sub hu]
  simp only [hR] at this
  nlinarith [this]

end MatrixChaos
