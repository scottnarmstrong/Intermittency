module

public import AnomalousScaling.Common.SubGaussian.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Sub-Gaussian bounds on finite quadratic sums -/

public section

open MeasureTheory AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency

/-- The sub-Gaussian scale of a finite Euclidean norm is at most the Euclidean
norm of the individual scales. No independence is needed. -/
theorem qordPsi2Norm_squareSum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset ι) {F : ι → Ω → ℝ}
    (hm : ∀ i ∈ s, Measurable (F i)) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i)
    (hψ : ∀ i ∈ s, psi2Norm (F i) μ ≤ ENNReal.ofReal (a i)) :
    psi2Norm (fun ω ↦ Real.sqrt (∑ i ∈ s, F i ω ^ 2)) μ ≤
      ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (a i) ^ 2)) := by
  by_cases hs : s.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simpa only [Finset.sum_empty, Real.sqrt_zero, ENNReal.ofReal_zero] using
      (psi2Norm_zero (μ := μ) (E := ℝ)).le
  let S := ∑ i ∈ s, (a i) ^ 2
  obtain ⟨j, hj⟩ := hs
  have hS : 0 < S := (sq_pos_of_pos (ha j hj)).trans_le
    (Finset.single_le_sum (f := fun i ↦ (a i) ^ 2) (fun i _ ↦ sq_nonneg _) hj)
  change _ ≤ ENNReal.ofReal (Real.sqrt S)
  rw [← one_mul (Real.sqrt S), ← zero_add (1 : ℝ)]
  apply le_ofReal_of_forall_pos (f := fun ε ↦ (ε + 1) * Real.sqrt S)
    ((continuous_id.add continuous_const).mul continuous_const)
  intro ε hε
  let V := ε + 1
  have hV : 0 < V := by dsimp only [V]; positivity
  apply psi2Norm_le_of_lintegral_le (mul_pos hV (Real.sqrt_pos.2 hS))
  let w (i : ι) := (a i) ^ 2 / S
  let E (i : ι) (ω : Ω) := F i ω ^ 2 / (V * a i) ^ 2
  have hw : (∑ i ∈ s, w i) = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hS.ne'
  have hwm (i) : 0 ≤ w i := div_nonneg (sq_nonneg _) hS.le
  let G (i : ι) (ω : Ω) := ENNReal.ofReal (w i) * ENNReal.ofReal (Real.exp (E i ω))
  calc
    _ ≤ ∫⁻ ω, ∑ i ∈ s, G i ω ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        mul_pow, Real.sq_sqrt hS.le]
      have he :
          (∑ i ∈ s, F i ω ^ 2) / (V ^ 2 * S) = ∑ i ∈ s, w i • E i ω := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [w, E, smul_eq_mul]
        have hai := (ha i hi).ne'
        field_simp
      rw [he]
      refine (ENNReal.ofReal_le_ofReal (convexOn_exp.map_sum_le
        (fun i _ ↦ hwm i) hw (fun i _ ↦ Set.mem_univ _))).trans_eq ?_
      simp only [smul_eq_mul]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hwm i) (Real.exp_pos _).le)]
      exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hwm i)
    _ = ∑ i ∈ s, ∫⁻ ω, G i ω ∂μ := by
      rw [lintegral_finsetSum]
      exact fun i hi ↦ measurable_const.mul
        ((Real.continuous_exp.measurable.comp ((hm i hi).pow_const 2 |>.div_const _)).ennreal_ofReal)
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (w i) * 2 := by
      apply Finset.sum_le_sum
      intro i hi
      dsimp only [G, E]
      have hme : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (F i ω ^ 2 / (V * a i) ^ 2))) :=
        (Real.continuous_exp.measurable.comp ((hm i hi).pow_const 2 |>.div_const _)).ennreal_ofReal
      rw [lintegral_const_mul _ hme]
      apply mul_le_mul_right
      have hlt : a i < V * a i := by
        dsimp only [V]
        nlinarith only [mul_pos hε (ha i hi)]
      have ht := lintegral_exp_sq_le_two_of_lt ((hψ i hi).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hV (ha i hi))).2 hlt))
      simpa only [Real.norm_eq_abs, sq_abs] using ht
    _ = 2 := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hwm i),
        hw, ENNReal.ofReal_one, one_mul]

end QuenchedIntermittency
