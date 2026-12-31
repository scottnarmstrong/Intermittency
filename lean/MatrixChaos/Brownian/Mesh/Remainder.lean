module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Quadratic remainder for the matrix exponential -/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace

namespace MatrixChaos.Brownian.Mesh

variable {d : ℕ}

open scoped Matrix.Norms.Frobenius in
private theorem mesh_norm_exp_sub_one_sub_le (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖exp A - 1 - A‖ ≤ ‖A‖ ^ 2 * Real.exp ‖A‖ := by
  have h := (hasSum_nat_add_iff' 2).2 (exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hsum : (∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹) • A ^ i) = 1 + A := by
    norm_num [Finset.sum_range_succ]
  rw [hsum, ← sub_sub] at h
  have hg := (exp_series_hasSum_exp' (𝕂 := ℝ) (‖A‖ : ℝ)).mul_left (‖A‖ ^ 2)
  rw [← Real.exp_eq_exp_ℝ] at hg
  refine h.norm_le_of_bounded hg fun n => ?_
  have hfac : ((n + 2).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2))
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  calc
    _ ≤ ((n + 2).factorial : ℝ)⁻¹ * ‖A‖ ^ (n + 2) :=
      mul_le_mul_of_nonneg_left (norm_pow_le' A (by omega)) (by positivity)
    _ ≤ (n.factorial : ℝ)⁻¹ * ‖A‖ ^ (n + 2) := mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- The Frobenius norm of the second-order exponential remainder. -/
theorem frobNorm_exp_sub_one_sub_le (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (exp A - 1 - A) ≤ frobNorm A ^ 2 * Real.exp (frobNorm A) := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm, frob_eq_sum_entries, Real.sqrt_eq_rpow,
    Matrix.frobenius_norm_def, Real.norm_eq_abs, Real.rpow_two, sq_abs, ← pow_two]
    using mesh_norm_exp_sub_one_sub_le A

end MatrixChaos.Brownian.Mesh
