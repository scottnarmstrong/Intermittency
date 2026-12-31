module

public import AnomalousScaling.Fresh.Fresh.Generator
public import AnomalousScaling.Fresh.Vector.Lemma
import AnomalousScaling.Fresh.Fresh.IndependentMoments
import AnomalousScaling.Fresh.Fresh.SecondMoments
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Common.Range.Arithmetic

/-!
# Vector moments with a reference covariance

The covariance of the sum determines the quadratic Taylor exponent of
Lemma 6.3. We compare that exponent to `A_d(p) τ` on a bounded interval.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open scoped ENNReal

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

private theorem abs_exp_sub_le_of_le {x y U : ℝ} (hx : x ≤ U) (hy : y ≤ U) :
    |Real.exp x - Real.exp y| ≤ Real.exp U * |x - y| := by
  have h (a b : ℝ) (hab : b ≤ a) (ha : a ≤ U) : Real.exp a - Real.exp b ≤ Real.exp U * (a - b) := by
    have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_nonneg a)
    rw [← Real.exp_add, show a + (b - a) = b by ring] at h'
    exact (show Real.exp a - Real.exp b ≤ Real.exp a * (a - b) by linarith only [h']).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr hab))
  rcases le_total y x with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h x y hxy hx
  · rw [abs_sub_comm (Real.exp x), abs_sub_comm x,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h y x hyx hy

private theorem sum_vectorGenerator_eq {d g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Fin g → Ω → Vec d} (hind : iIndepFun Z μ)
    (hsym : ∀ k, IdentDistrib (Z k) (fun ω ↦ -Z k ω) μ μ)
    (hLp : ∀ k i, MemLp (fun ω ↦ Z k ω i) 2 μ) {ζ : Vec d} (p : ℝ) :
    let G : Mat d := fun i j ↦ ∫ ω, (∑ k, Z k ω i) * (∑ k, Z k ω j) ∂μ
    (∑ k, ((p / 2 * ∫ ω, vecNorm (Z k ω) ^ 2 ∂μ) +
      (p * (p - 2) / 2 * ∫ ω, vecDot ζ (Z k ω) ^ 2 ∂μ))) =
        p / 2 * G.trace + p * (p - 2) / 2 * vecDot ζ (matVecMul G ζ) := by
  let G : Mat d := fun i j ↦ ∫ ω, (∑ k, Z k ω i) * (∑ k, Z k ω j) ∂μ
  have hG (i j : Fin d) : G i j = ∑ k, ∫ ω, Z k ω i * Z k ω j ∂μ := by
    refine integral_sum_mul_sum_of_indepFun hind (measurable_pi_apply i) (measurable_pi_apply j)
      Finset.univ (fun k _ ↦ hLp k i) (fun k _ ↦ hLp k j) fun k _ ↦ ?_
    have h : ∫ ω, Z k ω i ∂μ = ∫ ω, -Z k ω i ∂μ :=
      ((hsym k).comp (measurable_pi_apply i)).integral_eq
    rw [integral_neg] at h
    linarith only [h]
  have hnorm (k : Fin g) : (∫ ω, vecNorm (Z k ω) ^ 2 ∂μ) =
      ∑ i, ∫ ω, Z k ω i * Z k ω i ∂μ := by
    simp only [vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
    exact integral_finsetSum _ fun i _ ↦ (hLp k i).integrable_mul (hLp k i)
  have hdot (k : Fin g) : (∫ ω, vecDot ζ (Z k ω) ^ 2 ∂μ) =
      ∑ i, ∑ j, ζ i * ζ j * ∫ ω, Z k ω i * Z k ω j ∂μ := by
    simp only [pow_two, vecDot]
    exact integral_linear_mul_linear (hLp k) (hLp k) ζ
  have htr : (∑ k, ∫ ω, vecNorm (Z k ω) ^ 2 ∂μ) = G.trace := by
    simp only [hnorm, Matrix.trace, Matrix.diag, hG]
    exact Finset.sum_comm
  have hquad : (∑ k, ∫ ω, vecDot ζ (Z k ω) ^ 2 ∂μ) = vecDot ζ (matVecMul G ζ) := by
    simp only [hdot]
    simp only [vecDot, matVecMul, hG, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  change _ = p / 2 * G.trace + p * (p - 2) / 2 * vecDot ζ (matVecMul G ζ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htr, hquad]

/-- Lemma 6.3 with the reference covariance of the sum and the clock
exponent inserted. The two error terms retain their separate origins. -/
theorem exists_abs_integral_projectedSum_rpow_sub_exp_le_of_one_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {p : ℝ}, 1 ≤ p → ∀ {ζ : Vec d}, vecNorm ζ = 1 →
      ∀ {g : ℕ} {Z : Fin g → Ω → Vec d} {b : ℝ}, 0 ≤ b → iIndepFun Z μ →
      (∀ k, IdentDistrib (Z k) (fun ω ↦ -Z k ω) μ μ) →
      (∀ k, Measurable (Z k)) →
      (∀ k, psi2Norm (fun ω ↦ vecNorm (Z k ω)) μ ≤ ENNReal.ofReal b) →
      p ^ 2 * (g * b ^ 2) ≤ 1 →
      ∀ {τ e : ℝ}, 0 ≤ e → growthExponent d p * τ ≤ 1 →
      (∀ i j : Fin d, |(∫ ω, (∑ k, Z k ω i) * (∑ k, Z k ω j) ∂μ) -
        τ * freshV ζ i j| ≤ e) →
      |(∫ ω, vecNorm (ζ + ∑ k, Z k ω) ^ p ∂μ) - Real.exp (growthExponent d p * τ)| ≤
        C * (p ^ 2 * Real.sqrt (g * b ^ 2) ^ 3 + p ^ 4 * (g * b ^ 4)) +
          Real.exp 4 * (p ^ 2 * (d : ℝ) ^ 2 * e) := by
  obtain ⟨C, hC⟩ := abs_integral_vecNorm_add_sum_rpow_sub_exp_le_of_one_le d
  refine ⟨max C 0, le_max_right _ _, fun {Ω} _ μ _ p hp ζ hζ g Z b hb hind hsym hm hψ hsmall
    τ e he hτ hcov ↦ ?_⟩
  let G : Mat d := fun i j ↦ ∫ ω, (∑ k, Z k ω i) * (∑ k, Z k ω j) ∂μ
  let θ := ∑ k, ((p / 2 * ∫ ω, vecNorm (Z k ω) ^ 2 ∂μ) +
    (p * (p - 2) / 2 * ∫ ω, vecDot ζ (Z k ω) ^ 2 ∂μ))
  have hLp (k : Fin g) (i : Fin d) : MemLp (fun ω ↦ Z k ω i) 2 μ := by
    refine (memLp_two_and_integral_sq_le_of_psi2Norm
      ((measurable_pi_apply i).comp (hm k)) hb ?_).1
    refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans (hψ k)
    rw [Real.norm_of_nonneg (vecNorm_nonneg _)]
    exact PiLp.norm_apply_le (WithLp.toLp 2 (Z k ω)) i
  have hθ : |θ - growthExponent d p * τ| ≤ p ^ 2 * (d : ℝ) ^ 2 * e := by
    have h := sum_vectorGenerator_eq (ζ := ζ) hind hsym hLp p
    change θ = p / 2 * G.trace + p * (p - 2) / 2 * vecDot ζ (matVecMul G ζ) at h
    rw [h]
    exact abs_covarianceGenerator_sub_growth_le_of_one_le hd hζ he hp hcov
  have hθle : θ ≤ 4 := by
    have h1 (k : Fin g) : Integrable (fun ω ↦ vecNorm (Z k ω) ^ 2) μ ∧
        ∫ ω, vecNorm (Z k ω) ^ 2 ∂μ ≤ 8 * b ^ 2 := by
      have h := Vector.integral_pow_le_of_psi2Norm
        (Vector.continuous_euclideanVecNorm.measurable.comp (hm k)).aemeasurable (fun _ ↦ vecNorm_nonneg _) hb (hψ k)
        two_ne_zero
      refine ⟨h.1, h.2.trans_eq ?_⟩
      rw [mul_pow, mul_pow, Nat.cast_ofNat, Real.sq_sqrt (by norm_num)]
      ring
    have h2 (k : Fin g) : (∫ ω, vecDot ζ (Z k ω) ^ 2 ∂μ) ≤ 8 * b ^ 2 := by
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (h1 k).1
        (.of_forall fun ω ↦ ?_)).trans (h1 k).2
      have h := abs_vecDot_le_vecNorm_mul_vecNorm ζ (Z k ω)
      rw [hζ, one_mul] at h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hp0 : 0 ≤ p := by linarith only [hp]
    have hpq : 0 ≤ p * (p - 1) / 2 :=
      div_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp)) two_pos.le
    have hsum : θ ≤ ∑ _k : Fin g, 4 * (p ^ 2 * b ^ 2) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h := mul_le_mul_of_nonneg_left (h1 k).2 (show 0 ≤ p / 2 by positivity)
      have h' := mul_le_mul_of_nonneg_left (h2 k) hpq
      have h'' := mul_nonneg hp0 (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (vecDot ζ (Z k ω)))
      linarith only [h, h', h'']
    refine hsum.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [hsmall]
  have hsum : ∑ _k : Fin g, b ^ 2 = g * b ^ 2 := by simp
  have hv := (hC μ p hp ζ hζ g Z (fun _ ↦ b) hind hsym hψ (by rwa [hsum])).2
  change |(∫ ω, vecNorm (ζ + ∑ k, Z k ω) ^ p ∂μ) - Real.exp θ| ≤ _ at hv
  rw [hsum] at hv
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  refine (abs_sub_le _ (Real.exp θ) _).trans (add_le_add ?_ ?_)
  · exact hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (abs_exp_sub_le_of_le hθle (hτ.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_left hθ (Real.exp_nonneg _))

theorem exists_abs_integral_projectedSum_rpow_sub_exp_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {p : ℝ}, 2 ≤ p → ∀ {ζ : Vec d}, vecNorm ζ = 1 →
      ∀ {g : ℕ} {Z : Fin g → Ω → Vec d} {b : ℝ}, 0 ≤ b → iIndepFun Z μ →
      (∀ k, IdentDistrib (Z k) (fun ω ↦ -Z k ω) μ μ) →
      (∀ k, Measurable (Z k)) →
      (∀ k, psi2Norm (fun ω ↦ vecNorm (Z k ω)) μ ≤ ENNReal.ofReal b) →
      p ^ 2 * (g * b ^ 2) ≤ 1 →
      ∀ {τ e : ℝ}, 0 ≤ e → growthExponent d p * τ ≤ 1 →
      (∀ i j : Fin d, |(∫ ω, (∑ k, Z k ω i) * (∑ k, Z k ω j) ∂μ) -
        τ * freshV ζ i j| ≤ e) →
      |(∫ ω, vecNorm (ζ + ∑ k, Z k ω) ^ p ∂μ) - Real.exp (growthExponent d p * τ)| ≤
        C * (p ^ 2 * Real.sqrt (g * b ^ 2) ^ 3 + p ^ 4 * (g * b ^ 4)) +
          Real.exp 4 * (p ^ 2 * (d : ℝ) ^ 2 * e) := by
  obtain ⟨C, hC, h⟩ := exists_abs_integral_projectedSum_rpow_sub_exp_le_of_one_le d hd
  exact ⟨C, hC, fun {Ω} _ μ _ {p} hp ↦ h μ (p := p) (by linarith)⟩

end AnomalousScaling.Fresh
