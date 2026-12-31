module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Group.Matrix

/-! # The log determinant of one near-identity factor

The second-order expansion follows by differentiating the determinant and expanding the
inverse once more. This also supplies a neighborhood on which the determinant is positive.
-/

public section

open Matrix Set Filter Topology Polynomial
open scoped BigOperators

namespace MatrixChaos

variable {d : ℕ}

/-- The absolute trace is at most the dimension times the Frobenius norm. -/
theorem abs_trace_le_frobNorm (A : Matrix (Fin d) (Fin d) ℝ) :
    |A.trace| ≤ (d : ℝ) * frobNorm A := by
  calc
    _ ≤ ∑ i, |A i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, frobNorm A := Finset.sum_le_sum fun i _ => abs_apply_le_frobNorm A i i
    _ = _ := by simp

private theorem det_positive_near_one :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ A : Matrix (Fin d) (Fin d) ℝ, frobNorm A < ε → 0 < det (1 + A) := by
  let f : (Fin d → Fin d → ℝ) → ℝ := fun X => det (1 + Matrix.of X)
  have hc : Continuous f := (continuous_const.add continuous_id : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => 1 + X)).matrix_det
  have h₀ : f 0 = 1 := by simp [f]
  have he : ∀ᶠ X in 𝓝 (0 : Fin d → Fin d → ℝ), 0 < f X :=
    hc.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < f 0 by rw [h₀]; norm_num))
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro A hA
  apply H (y := Matrix.of.symm A)
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (hA.trans_le (min_le_left _ _))
  apply (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).mpr
  intro j
  rw [Real.norm_eq_abs]
  exact abs_apply_le_frobNorm A i j

private theorem hasDerivAt_det_line_zero (A : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ => det (1 + t • A)) (trace A) 0 := by
  let p := det (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C)
  have hp := p.hasDerivAt 0
  have heval (t : ℝ) : p.eval t = det (1 + t • A) := by
    change (Polynomial.evalRingHom t) (det (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C)) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.add_apply, Matrix.one_apply]
    split_ifs <;> simp only [Polynomial.eval_one, Polynomial.eval_zero, mul_comm t]
  have hder : p.derivative.eval 0 = trace A := Matrix.derivative_det_one_add_X_smul A
  simpa only [heval, hder] using hp

private theorem hasDerivAt_log_det_line (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (ht : det (1 + t • A) ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.log (det (1 + s • A))) (trace ((1 + t • A)⁻¹ * A)) t := by
  let U := 1 + t • A
  let V := U⁻¹ * A
  have hUV : U * V = A := Matrix.mul_nonsing_inv_cancel_left U A (isUnit_iff_ne_zero.mpr ht)
  have he (s : ℝ) : U * (1 + (s - t) • V) = 1 + s • A := by
    rw [mul_add, mul_one, mul_smul_comm, hUV]
    dsimp only [U]
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hzero : HasDerivAt (fun s : ℝ => det (1 + s • V)) (trace V) ((fun s : ℝ => s - t) t) := by
    simpa only [sub_self] using hasDerivAt_det_line_zero V
  have hder : HasDerivAt (fun s : ℝ => det (1 + s • A)) (det U * trace V) t := by
    have H := ((HasDerivAt.comp (h := fun s : ℝ => s - t) t hzero hshift).const_mul (det U))
    simp only [mul_one] at H
    convert H using 1
    funext s
    rw [← he s, det_mul]
    rfl
  have H := (Real.hasDerivAt_log ht).comp t hder
  change HasDerivAt _ ((det U)⁻¹ * (det U * trace V)) t at H
  rwa [← mul_assoc, inv_mul_cancel₀ ht, one_mul] at H

/-- Near the identity the determinant is positive, and its logarithm has the quadratic
expansion `tr A − tr(A²)/2` with uniform cubic error. -/
theorem log_det_one_add_cubic (d : ℕ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ A : Matrix (Fin d) (Fin d) ℝ, frobNorm A < ε →
      0 < det (1 + A) ∧
        |Real.log (det (1 + A)) - trace A + trace (A * A) / 2| ≤ K * frobNorm A ^ 3 := by
  obtain ⟨ε, hε, hε₂, Hε⟩ := det_positive_near_one (d := d)
  let K := (d : ℝ) * (2 * Real.sqrt d)
  refine ⟨ε, K, hε, by positivity, fun A hA => ⟨Hε A hA, ?_⟩⟩
  let W := fun t : ℝ => (1 + t • A)⁻¹
  let f := fun t : ℝ => Real.log (det (1 + t • A)) - t * trace A + t ^ 2 * (trace (A * A) / 2)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < det (1 + t • A) := by
    apply Hε
    rw [frobNorm_smul_eq, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (frobNorm_nonneg _) ht.2).trans_lt hA
  have hW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : W t + t • (W t * A) = 1 := by
    calc
      _ = W t * (1 + t • A) := by rw [mul_add, mul_one, mul_smul_comm]
      _ = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hpos t ht).ne')
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : frobNorm (W t) ≤ 2 * Real.sqrt d := by
    have he : W t = 1 + (-t) • (W t * A) := by
      rw [neg_smul, ← sub_eq_add_neg]
      exact eq_sub_of_add_eq (hW t ht)
    have h₁ := frobNorm_add_le (1 : Matrix (Fin d) (Fin d) ℝ) ((-t) • (W t * A))
    rw [frobNorm_one_eq, frobNorm_smul_eq, abs_neg, abs_of_nonneg ht.1, ← he] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (frobNorm_mul_le (W t) A) ht.1
    have h₃ : t * frobNorm A ≤ 1 / 2 :=
      (mul_le_of_le_one_left (frobNorm_nonneg _) ht.2).trans (hA.le.trans hε₂)
    have h₄ := mul_le_mul_of_nonneg_right h₃ (frobNorm_nonneg (W t))
    linarith only [h₁, h₂, h₄]
  have hlin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      W t * A = A - t • (A * A) + t ^ 2 • (W t * (A * A * A)) := by
    have h₁ := congrArg (· * A) (hW t ht)
    simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc] at h₁
    have h₂ := congrArg (· * A) h₁
    simp only [add_mul, smul_mul_assoc, mul_assoc] at h₂
    have he₁ := eq_sub_of_add_eq h₁
    have he₂ := eq_sub_of_add_eq h₂
    rw [he₁, he₂, smul_sub, smul_smul, pow_two]
    simp only [mul_assoc]
    abel_nf
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f (t ^ 2 * trace (W t * (A * A * A))) t := by
    have H := ((hasDerivAt_log_det_line A t (hpos t ht).ne').sub
      ((hasDerivAt_id t).mul_const (trace A))).add
      (((hasDerivAt_id t).pow 2).mul_const (trace (A * A) / 2))
    convert H using 1
    · rfl
    · change _ = trace (W t * A) - _ + _
      rw [hlin t ht, trace_add, trace_sub, trace_smul, trace_smul]
      norm_num [smul_eq_mul]
      ring
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖t ^ 2 * trace (W t * (A * A * A))‖ ≤ K * frobNorm A ^ 3 := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hpow : t ^ 2 ≤ 1 := by nlinarith only [ht.1, ht.2.le, sq_nonneg t, mul_nonneg ht.1 (sub_nonneg.mpr ht.2.le)]
    have hA₃ : frobNorm (A * A * A) ≤ frobNorm A ^ 3 := by
      calc
        _ ≤ frobNorm (A * A) * frobNorm A := frobNorm_mul_le _ _
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_right (frobNorm_mul_le A A) (frobNorm_nonneg A)
          linarith only [hh]
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) hpow).trans ((abs_trace_le_frobNorm _).trans ?_)
    dsimp only [K]
    rw [mul_assoc (d : ℝ)]
    exact mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans
      (mul_le_mul (hnorm t ht') hA₃ (frobNorm_nonneg _) (by positivity))) (Nat.cast_nonneg d)
  have htay := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t ht => (hf t ht).hasDerivWithinAt) hbound
  simpa [f, Real.norm_eq_abs] using htay

end MatrixChaos
