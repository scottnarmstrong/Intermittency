module

public import IntermittentField.Ext.IncRate.FreshMoment
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Fresh.Vector.Moments
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Independence in the block-mixing main term

Integrate the projected second moment against the two disjoint layers of
fresh shells, keeping the weight from the grandchild observation.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling.Proof
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem incrate_lagged_second_moment
    {T : Ω → Mat d} (hT : ∀ i j, MemLp (fun ω ↦ T ω i j) 2 μ)
    (hmean : ∀ i j, ∫ ω, T ω i j ∂μ = 0) (z : Vec d) :
    Integrable (fun ω ↦ vecNormSq (matVecMul (matTranspose (1 + T ω)) z)) μ ∧
      vecNormSq z ≤ ∫ ω, vecNormSq (matVecMul (matTranspose (1 + T ω)) z) ∂μ := by
  classical
  let f (i : Fin d) (ω : Ω) : ℝ := matVecMul (matTranspose (1 + T ω)) z i
  have hf (i : Fin d) (ω : Ω) : f i ω = z i + ∑ j, T ω j i * z j := by
    simp only [f, matVecMul, matTranspose, Matrix.transpose_apply, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib]
    congr 1
    simp [Matrix.one_apply, ite_mul]
  have hterm (i j : Fin d) : MemLp (fun ω ↦ T ω j i * z j) 2 μ :=
    (hT j i).mul_const (z j)
  have h (i : Fin d) : MemLp (f i) 2 μ := by
    rw [funext (hf i)]
    exact (memLp_const (z i)).add (memLp_finsetSum _ fun j _ ↦ hterm i j)
  have hm (i : Fin d) : (∫ ω, f i ω ∂μ) = z i := by
    simp only [hf]
    have hint (j : Fin d) : Integrable (fun ω ↦ T ω j i * z j) μ :=
      (hterm i j).integrable (by norm_num)
    rw [integral_add (f := fun _ ↦ z i) (integrable_const _) (integrable_finsetSum _ fun j _ ↦ hint j),
      integral_finsetSum _ (fun j _ ↦ hint j)]
    simp only [integral_mul_const, hmean, zero_mul, Finset.sum_const_zero, add_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h₂ (i : Fin d) : Integrable (fun ω ↦ f i ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq (h i).aestronglyMeasurable).1 (h i)
  have hJ (i : Fin d) : z i ^ 2 ≤ ∫ ω, f i ω ^ 2 ∂μ := by
    rw [← hm i]
    exact (Even.convexOn_pow (𝕜 := ℝ) (show Even (2 : ℕ) by decide)).map_integral_le
      (continuous_pow 2).continuousOn isClosed_univ (.of_forall fun _ ↦ Set.mem_univ _)
      ((h i).integrable (by norm_num)) (h₂ i)
  change Integrable (fun ω ↦ ∑ i, f i ω * f i ω) μ ∧
    (∑ i, z i * z i) ≤ ∫ ω, ∑ i, f i ω * f i ω ∂μ
  simp only [← sq]
  rw [integral_finsetSum _ (fun i _ ↦ h₂ i)]
  exact ⟨integrable_finsetSum _ fun i _ ↦ h₂ i, Finset.sum_le_sum fun i _ ↦ hJ i⟩

/-- If the two fresh factors are independent of their respective pasts, the
lower bound on the conditional projected second moment survives the preceding
centered layer with the original grandchild weight. -/
theorem incrate_two_layer_second_moment
    {η : Ω → Vec d} {T' T : Ω → Mat d}
    (hη : AEMeasurable η μ) (hT' : AEMeasurable T' μ) (hT : AEMeasurable T μ)
    (hind' : IndepFun η T' μ)
    (hind : IndepFun (fun ω ↦ (η ω, T' ω)) T μ)
    (hLp' : ∀ i j, MemLp (fun ω ↦ T' ω i j) 2 μ)
    (hmean' : ∀ i j, ∫ ω, T' ω i j ∂μ = 0)
    (hLp : ∀ i j, MemLp (fun ω ↦ T ω i j) 2 μ)
    (hmean : ∀ i j, ∫ ω, T ω i j ∂μ = 0)
    (hd : 2 ≤ d) {τ δ a p : ℝ} (hτ : 0 ≤ τ ∧ τ ≤ 1) (hδ : 0 ≤ δ)
    (hcov : ∀ i j k l, |(∫ ω, T ω i j * T ω k l ∂μ) -
      τ * AnomalousScaling.freshC d i j k l| ≤ δ)
    (ha : 0 ≤ a) (haτ : a ≤ τ / ((d : ℝ) + 2) - (d : ℝ) ^ 2 * δ)
    (hp : 2 ≤ p) {e : Vec d} (he : vecNorm e = 1) :
    ENNReal.ofReal a * (∫⁻ ω, ENNReal.ofReal (vecNorm (η ω) ^ p) ∂μ) ≤
      ∫⁻ ω, ENNReal.ofReal (vecNorm (η ω) ^ (p - 2) *
        vecDot (matVecMul (matTranspose (1 + T' ω)) (η ω)) (matVecMul (1 + T ω) e) ^ 2) ∂μ := by
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let ζ (z : Vec d) (B : Mat d) := matVecMul (matTranspose (1 + B)) z
  let w (z : Vec d) := vecNorm z ^ (p - 2)
  let F (z : (Vec d × Mat d) × Mat d) : ℝ :=
    w z.1.1 * vecDot (ζ z.1.1 z.1.2) (matVecMul (1 + z.2) e) ^ 2
  have hw (z : Vec d) : 0 ≤ w z := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hwcont : Continuous w :=
    AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.rpow_const (fun _ ↦ Or.inr (by linarith))
  have hF : Measurable F := by
    apply Continuous.measurable
    unfold F ζ matVecMul matTranspose vecDot
    fun_prop
  let H (z : Vec d × Mat d) : ℝ := (a * w z.1) * vecNormSq (ζ z.1 z.2)
  have hH : Measurable H := by
    apply Continuous.measurable
    unfold H ζ vecNormSq vecDot matVecMul matTranspose
    fun_prop
  change _ ≤ ∫⁻ ω, ENNReal.ofReal (F ((η ω, T' ω), T ω)) ∂μ
  rw [recurrence_lintegral_indepFun (hη.prodMk hT') hT hind hF.ennreal_ofReal]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (H (η ω, T' ω)) ∂μ := by
      have hηp : AEMeasurable (fun ω ↦ ENNReal.ofReal (vecNorm (η ω) ^ p)) μ :=
        ((AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.measurable.comp_aemeasurable
          hη).pow_const _).ennreal_ofReal
      rw [recurrence_lintegral_indepFun hη hT' hind' hH.ennreal_ofReal,
        ← lintegral_const_mul'' _ hηp]
      refine lintegral_mono fun ω ↦ ?_
      let z := η ω
      have h := incrate_lagged_second_moment hLp' hmean' z
      have hzw : vecNorm z ^ p = w z * vecNormSq z := by
        rw [← vecNorm_sq_eq_vecNormSq, ← Real.rpow_two, ← Real.rpow_add' (vecNorm_nonneg _) (by linarith : p - 2 + 2 ≠ 0)]
        congr 1
        ring
      change ENNReal.ofReal a * ENNReal.ofReal (vecNorm z ^ p) ≤
        ∫⁻ ω', ENNReal.ofReal (H (z, T' ω')) ∂μ
      simp only [H]
      simp_rw [ENNReal.ofReal_mul (mul_nonneg ha (hw z))]
      have hn : ∀ ω', 0 ≤ vecNormSq (ζ z (T' ω')) := fun _ ↦ by
        rw [← vecNorm_sq_eq_vecNormSq]
        positivity
      rw [lintegral_const_mul'' _ h.1.aemeasurable.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal h.1 (.of_forall hn),
        ← ENNReal.ofReal_mul ha, hzw, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg ha (hw z))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.2 (mul_nonneg ha (hw z)))
    _ ≤ _ := by
      refine lintegral_mono fun ω ↦ ?_
      let z := ζ (η ω) (T' ω)
      have h := incrate_fresh_projected_second_moment hd hτ hδ hLp hmean hcov z e he
      change ENNReal.ofReal ((a * w (η ω)) * vecNormSq z) ≤
        ∫⁻ ω', ENNReal.ofReal (w (η ω) * vecDot z (matVecMul (1 + T ω') e) ^ 2) ∂μ
      have hi := h.1.const_mul (w (η ω))
      rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ mul_nonneg (hw _) (sq_nonneg _)),
        integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm a, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right haτ (by rw [← vecNorm_sq_eq_vecNormSq]; positivity)).trans h.2) (hw _)

end IntermittentField
