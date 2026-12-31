module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import ScalarMultifractal.Frozen.Defs.tiltedLogVariance

/-! # The second derivative of the logarithm of a partition sum

For weights `P(Q) ∈ [0, 1]`, one of them positive, `L(q) = log ∑ P(Q)^q`, the sum over the cells with
`P(Q) > 0`, is smooth with `L'' = v(q)`, the variance of `log P(Q)` under the law proportional to
`P(Q)^q` (`sections/10-typical.tex:62`, Step 1); in particular `L` is convex. -/

public section

open Homogenization
open scoped ENNReal

namespace ScalarMultifractal.Curvature

variable {d : ℕ} {𝒬 : Finset (Set (Vec d))}

/-- The sum of `P(Q)^q` over the cells with `P(Q) > 0`. -/
@[expose] noncomputable def partitionSum (𝒬 : Finset (Set (Vec d))) (P : Set (Vec d) → ℝ≥0∞) (q : ℝ) : ℝ :=
  open Classical in ∑ Q ∈ 𝒬 with 0 < P Q, (P Q).toReal ^ q

/-- The derivative of `log ∑ P^q`: the mean of `log P` under the tilted law. -/
@[expose] noncomputable def tiltedLogMean (𝒬 : Finset (Set (Vec d))) (P : Set (Vec d) → ℝ≥0∞) (q : ℝ) : ℝ :=
  open Classical in
  (∑ Q ∈ 𝒬 with 0 < P Q, (P Q).toReal ^ q * Real.log (P Q).toReal) / partitionSum 𝒬 P q

variable (P : {w : Set (Vec d) → ℝ≥0∞ // (∀ Q ∈ 𝒬, w Q ≤ 1) ∧ ∃ Q ∈ 𝒬, 0 < w Q})

private theorem toReal_pos {Q : Set (Vec d)} (hQ : Q ∈ 𝒬) (h : 0 < P.1 Q) : 0 < (P.1 Q).toReal :=
  ENNReal.toReal_pos h.ne' ((P.2.1 Q hQ).trans_lt ENNReal.one_lt_top).ne

theorem partitionSum_pos (q : ℝ) : 0 < partitionSum 𝒬 P.1 q := by
  classical
  obtain ⟨Q, hQ, h⟩ := P.2.2
  exact Finset.sum_pos (fun Q hQ ↦ Real.rpow_pos_of_pos
    (toReal_pos P (Finset.mem_filter.1 hQ).1 (Finset.mem_filter.1 hQ).2) q)
    ⟨Q, Finset.mem_filter.2 ⟨hQ, h⟩⟩

private theorem hasDerivAt_sum (c : Set (Vec d) → ℝ) (q : ℝ) :
    open Classical in
    HasDerivAt (fun q ↦ ∑ Q ∈ 𝒬 with 0 < P.1 Q, (P.1 Q).toReal ^ q * c Q)
      (∑ Q ∈ 𝒬 with 0 < P.1 Q, (P.1 Q).toReal ^ q * Real.log (P.1 Q).toReal * c Q) q := by
  classical
  refine HasDerivAt.fun_sum fun Q hQ ↦ ?_
  obtain ⟨hQ, h⟩ := Finset.mem_filter.1 hQ
  exact (Real.hasStrictDerivAt_const_rpow (toReal_pos P hQ h) q).hasDerivAt.mul_const _

theorem hasDerivAt_log_partitionSum (q : ℝ) :
    HasDerivAt (fun q ↦ Real.log (partitionSum 𝒬 P.1 q)) (tiltedLogMean 𝒬 P.1 q) q := by
  have h := hasDerivAt_sum P (fun _ ↦ 1) q
  simp only [mul_one] at h
  exact h.log (partitionSum_pos P q).ne'

theorem hasDerivAt_tiltedLogMean (q : ℝ) :
    HasDerivAt (tiltedLogMean 𝒬 P.1) (tiltedLogVariance 𝒬 P q) q := by
  have h := hasDerivAt_sum P (fun _ ↦ 1) q
  simp only [mul_one] at h
  have hZ := (partitionSum_pos P q).ne'
  refine ((hasDerivAt_sum P (fun Q ↦ Real.log (P.1 Q).toReal) q).fun_div h hZ).congr_deriv ?_
  simp only [mul_assoc, ← sq, tiltedLogVariance]
  unfold partitionSum at hZ
  field_simp

theorem continuous_tiltedLogVariance : Continuous (tiltedLogVariance 𝒬 P) := by
  have hc (c : Set (Vec d) → ℝ) := continuous_iff_continuousAt.2 fun q ↦
    (hasDerivAt_sum P c q).continuousAt
  have h1 := hc fun _ ↦ 1
  simp only [mul_one] at h1
  have hZ (q : ℝ) := (partitionSum_pos P q).ne'
  exact ((hc fun Q ↦ Real.log (P.1 Q).toReal ^ 2).div h1 hZ).sub
    (((hc fun Q ↦ Real.log (P.1 Q).toReal).div h1 hZ).pow 2)

theorem tiltedLogVariance_nonneg (q : ℝ) : 0 ≤ tiltedLogVariance 𝒬 P q := by
  classical
  have hZ := partitionSum_pos P q
  unfold partitionSum at hZ
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (𝒬.filter fun Q ↦ 0 < P.1 Q)
    (r := fun Q ↦ (P.1 Q).toReal ^ q * Real.log (P.1 Q).toReal)
    (f := fun Q ↦ (P.1 Q).toReal ^ q * Real.log (P.1 Q).toReal ^ 2)
    (g := fun Q ↦ (P.1 Q).toReal ^ q)
    (fun Q _ ↦ by positivity) (fun Q _ ↦ by positivity) (fun Q _ ↦ le_of_eq (by ring))
  simp only [tiltedLogVariance]
  rw [sub_nonneg, div_pow, div_le_div_iff₀ (by positivity) hZ, sq (∑ Q ∈ _, _ ^ q), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hZ.le

end ScalarMultifractal.Curvature
