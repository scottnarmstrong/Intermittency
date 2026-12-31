module

public import QuenchedIntermittency.Ext.UpdB.OrderActive.Geometry
public import AnomalousScaling.Common.SubGaussian.Basic
import AnomalousScaling.Fresh.Shell.Laws
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Integrating the active-block net estimate -/

public section

open MeasureTheory Homogenization Book.Ch02 Matrix
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency.OrderActive

/-- The exponential-square certificate absorbs the quadratic net error. -/
theorem lintegral_exp_activeNet_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} (hW : Measurable W) {b δ t : ℝ} (hb : 0 < b)
    (hψ : psi2Norm W μ ≤ ENNReal.ofReal b) (ht : t * b ^ 2 ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * (2 * δ * W ω + W ω ^ 2 / 2))) ∂μ) ≤
      ENNReal.ofReal (2 * Real.exp (2 * (δ * (t * b)) ^ 2)) := by
  let c := 2 * (δ * (t * b)) ^ 2
  let E (ω : Ω) := ENNReal.ofReal (Real.exp (‖W ω‖ ^ 2 / b ^ 2))
  have hE : Measurable E := by dsimp [E]; fun_prop
  have hpoint (ω : Ω) : t * (2 * δ * W ω + W ω ^ 2 / 2) ≤ ‖W ω‖ ^ 2 / b ^ 2 + c := by
    let x := W ω / b
    have hx : W ω = b * x := by dsimp only [x]; field_simp
    rw [Real.norm_eq_abs, sq_abs, hx, mul_pow, mul_comm (b ^ 2), mul_div_cancel_right₀ _ (by positivity)]
    calc
      _ = 2 * (δ * (t * b)) * x + (t * b ^ 2) * x ^ 2 / 2 := by ring
      _ ≤ x ^ 2 + c := by
        have hscale := mul_le_mul_of_nonneg_right ht (sq_nonneg x)
        have hsq := sq_nonneg (x - 2 * (δ * (t * b)))
        dsimp only [c]
        nlinarith only [hscale, hsq]
  have hψ' : ∫⁻ ω, E ω ∂μ ≤ 2 :=
    lintegral_exp_sq_le_two_of_le hW.aestronglyMeasurable hb hψ
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp c) * E ω ∂μ := by
      refine lintegral_mono fun ω ↦ ?_
      dsimp only [E]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm c]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hpoint ω))
    _ ≤ _ := by
      rw [lintegral_const_mul _ hE, mul_comm (2 : ℝ), ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_ofNat]
      exact mul_le_mul_right hψ' _

private theorem lintegral_exp_add_le_of_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {q Q A B : ℝ}
    (hH : q.HolderConjugate Q) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hXq : (∫⁻ ω, ENNReal.ofReal (Real.exp (q * X ω)) ∂μ) ≤ ENNReal.ofReal A)
    (hYQ : (∫⁻ ω, ENNReal.ofReal (Real.exp (Q * Y ω)) ∂μ) ≤ ENNReal.ofReal B) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω + Y ω)) ∂μ) ≤ ENNReal.ofReal (A * B) := by
  let F (ω : Ω) := ENNReal.ofReal (Real.exp (X ω))
  let G (ω : Ω) := ENNReal.ofReal (Real.exp (Y ω))
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hH
    (f := F) (g := G) hX.exp.ennreal_ofReal.aemeasurable hY.exp.ennreal_ofReal.aemeasurable
  have hrX (ω : Ω) : F ω ^ q = ENNReal.ofReal (Real.exp (q * X ω)) := by
    dsimp only [F]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hH.nonneg, ← Real.exp_mul, mul_comm]
  have hrY (ω : Ω) : G ω ^ Q = ENNReal.ofReal (Real.exp (Q * Y ω)) := by
    dsimp only [G]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hH.symm.nonneg, ← Real.exp_mul,
      mul_comm]
  simp only [Pi.mul_apply, hrX, hrY] at h
  simp only [F, G, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at h
  have hq : 1 / q ≤ 1 := (div_le_one hH.pos).2 hH.lt.le
  have hQ : 1 / Q ≤ 1 := (div_le_one hH.symm.pos).2 hH.symm.lt.le
  rw [ENNReal.ofReal_mul (zero_le_one.trans hA)]
  refine h.trans (mul_le_mul' ?_ ?_)
  · exact (ENNReal.rpow_le_rpow hXq (one_div_nonneg.mpr hH.nonneg)).trans
      ((ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hA) hq).trans_eq
        (ENNReal.rpow_one _))
  · exact (ENNReal.rpow_le_rpow hYQ (one_div_nonneg.mpr hH.symm.nonneg)).trans
      ((ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hB) hQ).trans_eq
        (ENNReal.rpow_one _))

/-- The active matrix moment is bounded by the net cardinality times the
directional and error exponential bounds. -/
theorem lintegral_activeMatrix_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (T : Ω → Mat d) (hT : Measurable T) (N : Finset (Vec d))
    {δ P q Q A B : ℝ} (hP : 0 < P) (hH : q.HolderConjugate Q) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hnet : ∀ u : Vec d, vecNorm u = 1 → ∃ v ∈ N, vecNorm v = 1 ∧ vecNorm (u - v) ≤ δ)
    (hXq : ∀ v ∈ N, (∫⁻ ω, ENNReal.ofReal
      (Real.exp ((q * P) * vecDot v (matVecMul (T ω) v))) ∂μ) ≤ ENNReal.ofReal A)
    (hYQ : (∫⁻ ω, ENNReal.ofReal (Real.exp ((Q * P) *
      (2 * δ * matrixOperatorNorm (T ω) + matrixOperatorNorm (T ω) ^ 2 / 2))) ∂μ) ≤ ENNReal.ofReal B) :
    (∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (1 + T ω) ^ P) ∂μ) ≤
      ENNReal.ofReal ((N.card : ℝ) * (A * B)) := by
  let W (ω : Ω) := matrixOperatorNorm (T ω)
  let Y (ω : Ω) := P * (2 * δ * W ω + W ω ^ 2 / 2)
  have hW : Measurable W := ShellField.continuous_matrixOperatorNorm.measurable.comp hT
  have hY : Measurable Y := by dsimp only [Y]; fun_prop
  let X (v : Vec d) (ω : Ω) := P * vecDot v (matVecMul (T ω) v)
  have hX (v : Vec d) : Measurable (X v) := by
    change Measurable (fun ω ↦ P * (v ⬝ᵥ ((T ω) *ᵥ v)))
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hXq' (v : Vec d) (hv : v ∈ N) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (q * X v ω)) ∂μ) ≤ ENNReal.ofReal A := by
    simpa only [X, mul_assoc] using hXq v hv
  have hYQ' : (∫⁻ ω, ENNReal.ofReal (Real.exp (Q * Y ω)) ∂μ) ≤ ENNReal.ofReal B := by
    simpa only [W, Y, mul_assoc] using hYQ
  calc
    _ ≤ ∫⁻ ω, ∑ v ∈ N, ENNReal.ofReal (Real.exp (X v ω + Y ω)) ∂μ := by
      refine lintegral_mono fun ω ↦ (ENNReal.ofReal_le_ofReal
        (activeMatrix_rpow_le_net (T ω) N hP
          hnet)).trans_eq ?_
      simp only [X, Y, W, ← Real.exp_add, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ ↦ (Real.exp_pos _).le)]
    _ ≤ ∑ v ∈ N, ENNReal.ofReal (A * B) := by
      rw [lintegral_finsetSum N
        (f := fun v ω ↦ ENNReal.ofReal (Real.exp (X v ω + Y ω)))
        (fun v _ ↦ ((hX v).add hY).exp.ennreal_ofReal)]
      exact Finset.sum_le_sum fun v hv ↦
        lintegral_exp_add_le_of_bounds (hX v) hY hH hA hB (hXq' v hv) hYQ'
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
        (Nat.cast_nonneg N.card)]

end QuenchedIntermittency.OrderActive
