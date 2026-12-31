module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.Probability.Moments.Variance

/-! # Averages of independent copies of a random matrix (Section 14.1, Step 2a)

Source: `sections/14b-one.tex:48-49`. If the mean of the copies is `c Id` with `c ≥ 2β`, and the
squared Frobenius norm has mean at most `C₂`, then the average of `J` independent copies is at least
`β Id` outside an event of probability `C₂ / (J β²)`, by Chebyshev's inequality for the entries. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- `A ⪰ β Id` when `A - c Id` has Frobenius norm less than `β` and `2β ≤ c`. -/
private theorem quad_ge {A : Mat d} {β c : ℝ} (hc : 2 * β ≤ c) (hβ : 0 < β)
    (h : ∑ a, ∑ b, (A a b - c * (1 : Mat d) a b) ^ 2 < β ^ 2) (ξ : Vec d) :
    β * vecNormSq ξ ≤ vecDot ξ (matVecMul A ξ) := by
  have hsplit : vecDot ξ (matVecMul A ξ) = c * vecNormSq ξ +
      ∑ a, ∑ b, (ξ a * ξ b) * (A a b - c * (1 : Mat d) a b) := by
    have h₁ : ∑ a, ∑ b, (ξ a * ξ b) * (c * (1 : Mat d) a b) = c * vecNormSq ξ := by
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, vecNormSq, vecDot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have h₂ : ∑ a, ∑ b, (ξ a * ξ b) * A a b = vecDot ξ (matVecMul A ξ) := by
      simp only [vecDot, matVecMul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp only [mul_sub, Finset.sum_sub_distrib, h₁, h₂]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun p ↦ ξ p.1 * ξ p.2) (fun p ↦ A p.1 p.2 - c * (1 : Mat d) p.1 p.2)
  simp only [Fintype.sum_prod_type] at hcs
  have hξ : ∑ a, ∑ b, (ξ a * ξ b) ^ 2 = vecNormSq ξ ^ 2 := by
    simp only [vecNormSq, vecDot, sq (∑ _, _), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hξ] at hcs
  have h₀ := vecNormSq_nonneg ξ
  have h₁ : |∑ a, ∑ b, (ξ a * ξ b) * (A a b - c * (1 : Mat d) a b)| ≤ vecNormSq ξ * β := by
    refine abs_le_of_sq_le_sq ((hcs.trans (mul_le_mul_of_nonneg_left h.le (sq_nonneg _))).trans_eq
      (mul_pow _ _ 2).symm) (by positivity)
  have h₂ := (abs_le.1 h₁).1
  have h₃ := mul_le_mul_of_nonneg_right hc h₀
  linarith only [hsplit, h₂, h₃]

/-- **Chebyshev's inequality of Step 2a.** For `J` independent random matrices with mean `c Id`,
`c ≥ 2β`, and `𝔼 |X_i|_F² ≤ C₂`, the average is not `⪰ β Id` with probability at most `C₂/(Jβ²)`. -/
theorem average_not_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : ℕ} (hJ : 0 < J) {X : Fin J → Ω → Mat d} {c β C₂ : ℝ} (hβ : 0 < β) (hc : 2 * β ≤ c)
    (hX : ∀ i a b, MemLp (fun ω ↦ X i ω a b) 2 P) (hind : iIndepFun X P)
    (hmean : ∀ i a b, ∫ ω, X i ω a b ∂P = c * (1 : Mat d) a b)
    (hC₂ : ∀ i, ∑ a, ∑ b, ∫ ω, X i ω a b ^ 2 ∂P ≤ C₂) :
    P {ω | ¬ ∀ ξ : Vec d, β * vecNormSq ξ ≤
        vecDot ξ (matVecMul ((J : ℝ)⁻¹ • ∑ i, X i ω) ξ)} ≤ ENNReal.ofReal (C₂ / (J * β ^ 2)) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  let S (a b : Fin d) (ω : Ω) : ℝ := (J : ℝ)⁻¹ * ∑ i, X i ω a b
  have hS (a b : Fin d) : MemLp (S a b) 2 P :=
    (memLp_finsetSum _ fun i _ ↦ hX i a b).const_mul _
  have hSm (a b : Fin d) : ∫ ω, S a b ω ∂P = c * (1 : Mat d) a b := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX i a b).integrable one_le_two]
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hvar (a b : Fin d) : ∫ ω, (S a b ω - c * (1 : Mat d) a b) ^ 2 ∂P ≤
      (J : ℝ)⁻¹ ^ 2 * ∑ i, ∫ ω, X i ω a b ^ 2 ∂P := by
    have h₁ : ∫ ω, (S a b ω - c * (1 : Mat d) a b) ^ 2 ∂P = variance (S a b) P := by
      rw [variance_eq_integral (hS a b).aestronglyMeasurable.aemeasurable, hSm]
    have h₂ : variance (∑ i, fun ω ↦ X i ω a b) P = ∑ i, variance (fun ω ↦ X i ω a b) P :=
      IndepFun.variance_sum (fun i _ ↦ hX i a b) fun i _ j _ hij ↦ (hind.indepFun hij).comp
        (φ := fun A : Mat d ↦ A a b) (ψ := fun A : Mat d ↦ A a b)
        ((measurable_pi_apply b).comp (measurable_pi_apply a))
        ((measurable_pi_apply b).comp (measurable_pi_apply a))
    have h₃ : S a b = fun ω ↦ (J : ℝ)⁻¹ * (∑ i, fun ω ↦ X i ω a b) ω := by
      funext ω
      simp only [S, Finset.sum_apply]
    rw [h₁, h₃, variance_const_mul, h₂]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      variance_le_expectation_sq (hX i a b).aestronglyMeasurable) (sq_nonneg _)
  let Y (ω : Ω) : ℝ := ∑ a, ∑ b, (S a b ω - c * (1 : Mat d) a b) ^ 2
  have hint (a b : Fin d) : Integrable (fun ω ↦ (S a b ω - c * (1 : Mat d) a b) ^ 2) P :=
    ((hS a b).sub (memLp_const _)).integrable_sq
  have hYi : Integrable Y P := integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b
  have hYm : ∫ ω, Y ω ∂P ≤ C₂ / J := by
    calc ∫ ω, Y ω ∂P = ∑ a, ∑ b, ∫ ω, (S a b ω - c * (1 : Mat d) a b) ^ 2 ∂P := by
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
          exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hint a b
      _ ≤ ∑ a, ∑ b, (J : ℝ)⁻¹ ^ 2 * ∑ i, ∫ ω, X i ω a b ^ 2 ∂P :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hvar a b
      _ = (J : ℝ)⁻¹ ^ 2 * ∑ i, ∑ a, ∑ b, ∫ ω, X i ω a b ^ 2 ∂P := by
          simp only [← Finset.mul_sum]
          congr 1
          rw [eq_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ ≤ (J : ℝ)⁻¹ ^ 2 * (J * C₂) := by
          gcongr
          exact (Finset.sum_le_card_nsmul _ _ C₂ fun i _ ↦ hC₂ i).trans_eq (by simp)
      _ = C₂ / J := by field_simp
  have hsub : {ω | ¬ ∀ ξ : Vec d, β * vecNormSq ξ ≤
      vecDot ξ (matVecMul ((J : ℝ)⁻¹ • ∑ i, X i ω) ξ)} ⊆ {ω | β ^ 2 ≤ Y ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    by_contra! h
    refine hω (quad_ge hc hβ (lt_of_eq_of_lt ?_ h))
    simp only [Y, S, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have h := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ sq_nonneg (S a b ω - c * (1 : Mat d) a b)) hYi (β ^ 2)
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 ?_)
  have h' := (le_div_iff₀ hJ0).1 (h.trans hYm)
  linarith only [h']

end ScalarMultifractal.One.Blocks
