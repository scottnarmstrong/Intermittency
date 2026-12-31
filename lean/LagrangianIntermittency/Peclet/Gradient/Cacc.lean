module

public import LagrangianIntermittency.Peclet.Gradient.Test
public import LagrangianIntermittency.Peclet.Gradient.Step

/-!
# The Caccioppoli inequality of Lemma 5.1 (`05-peclet.tex:14-16`)

For `-∇·(Id + b)∇u = 0` with `b` skew-valued and `‖b‖ ≤ M`, and `φ ∈ C_c^∞(U)`, testing the equation
with `φ² u` gives `∫ φ² |∇u|² ≤ 4 d K² (1 + M)² ∫ u²`, where `K` bounds `‖∇φ‖`: the term
`φ² b∇u·∇u` vanishes because `b ζ·ζ = 0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `‖(Id + B) w‖ ≤ (1 + ‖B‖) ‖w‖`. -/
theorem ligrad_vecNorm_one_add_le (B : Mat d) [NeZero d] (w : Vec d) :
    vecNorm (matVecMul (1 + B) w) ≤ (1 + matrixOperatorNorm B) * vecNorm w := by
  have h1 : matVecMul (1 : Mat d) w = w := by
    funext i; simp [matVecMul, Matrix.one_apply, Finset.sum_ite_eq]
  have := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm B w
  rw [add_matVecMul, h1]
  calc vecNorm (w + matVecMul B w) ≤ vecNorm w + vecNorm (matVecMul B w) := by
        simpa [vecNorm] using norm_add_le (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))
          (WithLp.toLp 2 (matVecMul B w))
    _ ≤ _ := by nlinarith

/-- `|∇φ| ≤ √d K` when the (sup-norm) derivative is bounded by `K`. -/
theorem ligrad_vecNorm_fderiv_le {φ : Vec d → ℝ} {x : Vec d} {K : ℝ} (hK : ‖fderiv ℝ φ x‖ ≤ K) :
    vecNorm (fun i ↦ fderiv ℝ φ x (basisVec i)) ≤ Real.sqrt d * K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hb : ∀ i : Fin d, ‖basisVec i‖ ≤ 1 := fun i ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ by
      by_cases h : j = i <;> simp [basisVec, h]
  have hi : ∀ i, (fderiv ℝ φ x (basisVec i)) ^ 2 ≤ K ^ 2 := fun i ↦ by
    have h : |fderiv ℝ φ x (basisVec i)| ≤ K := by
      simpa only [Real.norm_eq_abs] using
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hK (hb i) (norm_nonneg _) hK0)).trans
          (by rw [mul_one])
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [show Real.sqrt d * K = Real.sqrt (d * K ^ 2) by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hK0]]
  refine Real.le_sqrt_of_sq_le ?_
  rw [vecNorm_sq_eq_vecNormSq]
  simp only [vecNormSq, vecDot]
  calc ∑ i, fderiv ℝ φ x (basisVec i) * fderiv ℝ φ x (basisVec i)
      ≤ ∑ _i : Fin d, K ^ 2 := Finset.sum_le_sum fun i _ ↦ by nlinarith [hi i]
    _ = d * K ^ 2 := by simp


/-- **Caccioppoli** (`05:16`): `∫_U φ² |∇u|² ≤ 4 d K² (1 + M)² ∫_U u²` for a weak solution of
`-∇·(Id + b)∇u = 0` in a bounded open convex `U`, `b` skew with `‖b‖ ≤ M`, `φ ∈ C_c^∞(U)` with
`|φ| ≤ 1` and `‖∇φ‖ ≤ K`. -/
theorem ligrad_caccioppoli [NeZero d] {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    {b : Vec d → Mat d} (hb : Measurable b) {M : ℝ} (hM : 0 ≤ M)
    (hskew : ∀ x ∈ U, matTranspose (b x) = -b x) (hbM : ∀ x ∈ U, matrixOperatorNorm (b x) ≤ M)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (h1 : ∀ x, |φ x| ≤ 1) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ φ x‖ ≤ K)
    {u : H1Function U} (hu : IsDivFormWeakSolutionOn (fun x ↦ 1 + b x) U u 0) :
    ∫ x in U, φ x ^ 2 * vecNormSq (u.grad x) ≤ 4 * d * K ^ 2 * (1 + M) ^ 2 * ∫ x in U, u x ^ 2 := by
  have : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨ψ, -, hψgrad⟩ := ligrad_exists_test hU u hφ hc hs
  have hweak := hu ψ
  have hGu : MemVectorL2 U u.grad := u.grad_memVectorL2
  have hca : CoefficientIdentityDistanceLE U (fun x ↦ 1 + b x) M := by
    refine (ae_restrict_iff' hU.isOpen.measurableSet).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
    simpa using (ligrad_applyMat_norm_le (b x)).trans (hbM x hx)
  have hbG : MemVectorL2 U (fun x ↦ matVecMul (b x) (u.grad x)) := by
    simpa using memVectorL2_coefficientSubIdentity_mul (measurable_const.add hb).aemeasurable hca
      hGu
  have h1m : ∀ w : Vec d, matVecMul (1 : Mat d) w = w := fun w ↦ by
    funext i; simp [matVecMul, Matrix.one_apply, Finset.sum_ite_eq]
  have hF : MemVectorL2 U (fun x ↦ matVecMul (1 + b x) (u.grad x)) := by
    have e : (fun x ↦ matVecMul (1 + b x) (u.grad x)) =
        u.grad + fun x ↦ matVecMul (b x) (u.grad x) := by
      funext x; simp [add_matVecMul, h1m]
    rw [e]; exact hGu.add hbG
  have hint := integrableOn_vecDot_of_memVectorL2 hF ψ.toH1Function.grad_memVectorL2
  -- the pointwise identity for the integrand
  set G : Vec d → Vec d := fun x i ↦ fderiv ℝ φ x (basisVec i) with hGdef
  have hpt : ∀ᵐ x ∂volume.restrict U, vecDot (matVecMul (1 + b x) (u.grad x)) (ψ.toH1Function.grad x) =
      φ x ^ 2 * vecNormSq (u.grad x) +
        2 * φ x * u x * vecDot (matVecMul (1 + b x) (u.grad x)) (G x) := by
    filter_upwards [hψgrad, ae_restrict_mem hU.isOpen.measurableSet] with x hx hxU
    have hdφ : fderiv ℝ (fun y ↦ φ y ^ 2) x = (2 * φ x) • fderiv ℝ φ x := by
      have := ((hφ.differentiable (by simp)) x).hasFDerivAt.pow 2
      simpa using this.fderiv
    have hψx : ψ.toH1Function.grad x = φ x ^ 2 • u.grad x + (2 * φ x * u x) • G x := by
      rw [hx]; funext i; simp [hdφ, G]; ring
    rw [hψx, vecDot_add_right, vecDot_smul_right, vecDot_smul_right, add_matVecMul, h1m,
      vecDot_add_left, vecDot_matVecMul_self_eq_zero_of_skew (hskew x hxU), add_zero]
    simp only [vecNormSq]
  set A : Vec d → ℝ := fun x ↦ φ x ^ 2 * vecNormSq (u.grad x) with hA
  set B : Vec d → ℝ := fun x ↦ 2 * φ x * u x * vecDot (matVecMul (1 + b x) (u.grad x)) (G x)
    with hB
  have hAint : IntegrableOn A U := by
    refine (integrableOn_vecNormSq_of_memVectorL2 hGu).mono'
      ((hφ.continuous.pow 2).aestronglyMeasurable.mul
        (integrableOn_vecNormSq_of_memVectorL2 hGu).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have := vecNormSq_nonneg (u.grad x)
    have h2 : φ x ^ 2 ≤ 1 := by nlinarith [abs_nonneg (φ x), h1 x, sq_abs (φ x)]
    simp only [hA, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) this)]
    nlinarith
  have hBint : IntegrableOn B U := by
    refine (hint.sub hAint).congr ?_
    filter_upwards [hpt] with x hx
    simp only [Pi.sub_apply, hx, hA, hB]; ring
  have hsum : (∫ x in U, A x) + ∫ x in U, B x = 0 := by
    rw [← integral_add hAint hBint]
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at hweak
    rw [← hweak]
    exact integral_congr_ae (by filter_upwards [hpt] with x hx; rw [hx])
  have hu2 : IntegrableOn (fun x ↦ u x ^ 2) U := u.memL2.integrable_sq
  have hpB : ∀ x ∈ U, |B x| ≤ 1 / 2 * A x + 2 * d * K ^ 2 * (1 + M) ^ 2 * u x ^ 2 := by
    intro x hx
    have hF := ligrad_vecNorm_one_add_le (b x) (u.grad x)
    have hF' := hF.trans (mul_le_mul_of_nonneg_right (show 1 + matrixOperatorNorm (b x) ≤ 1 + M by linarith [hbM x hx])
      (vecNorm_nonneg _))
    have hGn := ligrad_vecNorm_fderiv_le (hK x)
    have hdot := abs_vecDot_le_vecNorm_mul_vecNorm (matVecMul (1 + b x) (u.grad x)) (G x)
    set n := vecNorm (u.grad x)
    set t := Real.sqrt d * K * (1 + M) * |u x| with ht
    set s := |φ x| * n with hs
    have hn := vecNorm_nonneg (u.grad x)
    have hBle : |B x| ≤ 2 * s * t := by
      simp only [hB, abs_mul, abs_two]
      calc 2 * |φ x| * |u x| * |vecDot (matVecMul (1 + b x) (u.grad x)) (G x)|
          ≤ 2 * |φ x| * |u x| * (((1 + M) * n) * (Real.sqrt d * K)) :=
            mul_le_mul_of_nonneg_left (hdot.trans (mul_le_mul hF' hGn (vecNorm_nonneg _)
              (by positivity))) (by positivity)
        _ = 2 * s * t := by simp only [hs, ht]; ring
    have hs2 : s ^ 2 = A x := by
      simp only [hs, hA, mul_pow, sq_abs]
      rw [show n ^ 2 = vecNormSq (u.grad x) from vecNorm_sq_eq_vecNormSq _]
    have ht2 : t ^ 2 = d * K ^ 2 * (1 + M) ^ 2 * u x ^ 2 := by
      simp only [ht, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg d)]
    nlinarith [sq_nonneg (s - 2 * t)]
  have hbound : ∫ x in U, |B x| ≤ ∫ x in U, (1 / 2 * A x + 2 * d * K ^ 2 * (1 + M) ^ 2 * u x ^ 2) :=
    setIntegral_mono_on hBint.abs ((hAint.const_mul _).add (hu2.const_mul _)) hU.isOpen.measurableSet
      hpB
  rw [integral_add (hAint.const_mul _) (hu2.const_mul _), integral_const_mul,
    integral_const_mul] at hbound
  have := (neg_le_abs (∫ x in U, B x)).trans (abs_integral_le_integral_abs (f := B))
  linarith

end LagrangianIntermittency
