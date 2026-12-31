module

public import AnomalousScaling.Frozen.Defs.sigmaBar
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Matrix and `L^p` tools for the properties of the energy measure (Theorem 3.1(d))

`ivprop_S X = Σ |X_{ij}|` is the entrywise `ℓ¹` size of a matrix: it dominates the operator norm
(`ivprop_opNorm_le_S`), is dominated by `d² |X|_op` (`ivprop_S_le_opNorm`), and for a positive
semidefinite matrix it is at most `d · tr` (`ivprop_S_le_trace`). `ivprop_lintegral_rpow_le` is
Jensen for `p ≤ 1` on a probability space.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The entrywise `ℓ¹` size of a matrix. -/
@[expose] def ivprop_S (X : Mat d) : ℝ := ∑ i, ∑ j, |X i j|

theorem ivprop_S_nonneg (X : Mat d) : 0 ≤ ivprop_S X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem ivprop_S_sub_le (X Y : Mat d) : ivprop_S X ≤ ivprop_S Y + ivprop_S (X - Y) := by
  unfold ivprop_S
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa using abs_add_le (Y i j) (X i j - Y i j)

theorem ivprop_S_neg (X : Mat d) : ivprop_S (-X) = ivprop_S X := by simp [ivprop_S]


theorem ivprop_continuous_S : Continuous fun X : Mat d ↦ ivprop_S X := by
  unfold ivprop_S
  fun_prop

theorem ivprop_opNorm_le_S (X : Mat d) : matrixOperatorNorm X ≤ ivprop_S X :=
  (matrixOperatorNorm_le_matrixFrobeniusNorm X).trans (matrixFrobeniusNorm_le_sum_abs_entries X)

theorem ivprop_S_le_opNorm (X : Mat d) : ivprop_S X ≤ d * d * matrixOperatorNorm X := by
  unfold ivprop_S
  calc ∑ i, ∑ j, |X i j| ≤ ∑ _i : Fin d, ∑ _j : Fin d, matrixOperatorNorm X :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_entry_le_matrixOperatorNorm X i j
    _ = d * d * matrixOperatorNorm X := by simp [mul_assoc]

theorem ivprop_abs_le_S (X : Mat d) (i j : Fin d) : |X i j| ≤ ivprop_S X :=
  (Finset.single_le_sum (f := fun j ↦ |X i j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j, |X i j|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      abs_nonneg _) (Finset.mem_univ i))

theorem ivprop_abs_trace_le_S (X : Mat d) : |X.trace| ≤ ivprop_S X := by
  unfold ivprop_S Matrix.trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [Matrix.diag_apply]
  exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ |X i j|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)

theorem ivprop_two_abs_le {A : Mat d} (hA : A.PosSemidef) (i j : Fin d) :
    2 * |A i j| ≤ A i i + A j j := by
  by_cases hij : i = j
  · subst hij
    have := hA.diag_nonneg (i := i)
    rw [abs_of_nonneg this]; linarith
  · have h2 := (hA.submatrix ![i, j]).det_nonneg
    have hs : A j i = A i j := by simpa using hA.1.apply i j
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hs] at h2
    have h0 := hA.diag_nonneg (i := i)
    have h1 := hA.diag_nonneg (i := j)
    by_contra h
    have h' := not_le.1 h
    nlinarith [sq_abs (A i j), abs_nonneg (A i j), sq_nonneg (A i i - A j j), mul_pos (sub_pos.2 h') (by linarith : 0 < 2 * |A i j| + (A i i + A j j))]

/-- For a positive semidefinite matrix the entrywise size is at most `d` times the trace. -/
theorem ivprop_S_le_trace {A : Mat d} (hA : A.PosSemidef) : ivprop_S A ≤ d * A.trace := by
  unfold ivprop_S Matrix.trace
  have h : ∀ i j, |A i j| ≤ (A i i + A j j) / 2 := fun i j ↦ by linarith [ivprop_two_abs_le hA i j]
  calc ∑ i, ∑ j, |A i j| ≤ ∑ i, ∑ j, (A i i + A j j) / 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
    _ = d * ∑ i, A.diag i := by
        simp only [Matrix.diag_apply, add_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
        ring

/-- Jensen on a probability space: `∫⁻ f^p ≤ (∫⁻ f)^p` for `0 < p ≤ 1`. -/
theorem ivprop_lintegral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) : ∫⁻ ω, f ω ^ p ∂P ≤ (∫⁻ ω, f ω ∂P) ^ p := by
  rcases hp1.eq_or_lt with rfl | hlt
  · simp
  have hq : (1 - p) ≠ 0 := by linarith
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq P (p := 1 / p) (q := 1 / (1 - p))
    (Real.holderConjugate_iff.2 ⟨by rw [lt_div_iff₀ hp]; linarith, by field_simp; ring⟩) (f := fun ω ↦ f ω ^ p)
    (g := fun _ ↦ 1) (hf.pow_const p) aemeasurable_const
  simp only [mul_one, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', lintegral_const,
    measure_univ, one_div, ENNReal.one_rpow, mul_one] at this
  simpa using this

end IntermittentField
