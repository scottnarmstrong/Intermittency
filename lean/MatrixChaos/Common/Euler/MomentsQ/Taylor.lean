module

public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A second-order Taylor bound for Frobenius powers -/

public section

open scoped RealInnerProductSpace
open Set Filter Topology

namespace MatrixChaos

variable {d : ℕ}

private theorem taylor_le_of_second_deriv {f g k : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (k t) t)
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, k t ≤ M) :
    f 1 ≤ f 0 + g 0 + M / 2 := by
  have hd₁ (t : ℝ) : HasDerivAt (fun s => g 0 + M * s - g s) (M - k t) t :=
    by
      convert (((hasDerivAt_id t).const_mul M).const_add (g 0)).sub (hg t) using 1
      · rfl
      · rw [mul_one]
  have hc₁ : MonotoneOn (fun s => g 0 + M * s - g s) (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t => (hd₁ t).continuousAt).continuousOn
      (fun t _ => (hd₁ t).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (hk t (interior_subset ht)))
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ g 0 + M * t - g t := by
    simpa only [mul_zero, add_zero, sub_self] using hc₁ (left_mem_Icc.mpr zero_le_one) ht ht.1
  have hd₂ (t : ℝ) : HasDerivAt (fun s => f 0 + g 0 * s + M / 2 * s ^ 2 - f s)
      (g 0 + M * t - g t) t := by
    convert ((((hasDerivAt_id t).const_mul (g 0)).const_add (f 0)).add
      (((hasDerivAt_id t).pow 2).const_mul (M / 2))).sub (hf t) using 1
    · rfl
    · norm_num
      ring
  have hc₂ : MonotoneOn (fun s => f 0 + g 0 * s + M / 2 * s ^ 2 - f s) (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t => (hd₂ t).continuousAt).continuousOn
      (fun t _ => (hd₂ t).hasDerivWithinAt)
      (fun t ht => hb t (interior_subset ht))
  have hi := hc₂ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  norm_num at hi
  linarith

private theorem norm_rpow_line_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : ℝ} (hq : 2 < q) (X Y : E) :
    ‖X + Y‖ ^ q ≤ ‖X‖ ^ q + q * ‖X‖ ^ (q - 2) * ⟪X, Y⟫ +
      q * (q - 1) * (‖X‖ + ‖Y‖) ^ (q - 2) * ‖Y‖ ^ 2 / 2 := by
  let W := fun t : ℝ => X + t • Y
  let f := fun t => ‖W t‖ ^ q
  let g := fun t => q * ‖W t‖ ^ (q - 2) * ⟪W t, Y⟫
  let k := fun t => q * ‖W t‖ ^ (q - 2) * ‖Y‖ ^ 2 +
    q * (q - 2) * ‖W t‖ ^ (q - 4) * ⟪W t, Y⟫ ^ 2
  have hw (t : ℝ) : HasDerivAt W Y t := by
    convert (hasDerivAt_const t X).add ((hasDerivAt_id t).smul_const Y) using 1
    · rfl
    · simp only [one_smul, zero_add]
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    convert (hasFDerivAt_norm_rpow (W t) (by linarith : 1 < q)).comp_hasDerivAt t (hw t) using 1
    · rfl
    · simp only [g, smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hg (t : ℝ) : HasDerivAt g (k t) t := by
    by_cases hz : W t = 0
    · have hWt (s : ℝ) : W (t + s) = s • Y := by
        simp only [W, add_smul, ← add_assoc, hz, zero_add]
      have hkt : k t = 0 := by simp [k, hz, Real.zero_rpow (sub_ne_zero.mpr hq.ne')]
      rw [hkt, hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun s : ℝ => q * ‖s • Y‖ ^ (q - 2) * ‖Y‖ ^ 2)
          (𝓝[≠] 0) (𝓝 (q * ‖(0 : ℝ) • Y‖ ^ (q - 2) * ‖Y‖ ^ 2)) := by
        exact ((continuous_const.mul
          ((continuous_id.smul continuous_const).norm.rpow_const (fun _ => Or.inr (by linarith)))).mul
          continuous_const).continuousAt.continuousWithinAt
      simp only [zero_smul, norm_zero, Real.zero_rpow (sub_ne_zero.mpr hq.ne'), mul_zero,
        zero_mul] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 0 := hs
      simp only [g, hWt, hz, inner_zero_left, mul_zero, sub_zero, real_inner_smul_left,
        real_inner_self_eq_norm_sq, smul_eq_mul]
      field_simp
    · have hn : ‖W t‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have hs (s : ℝ) : ‖W s‖ ^ (q - 2) = (‖W s‖ ^ (2 : ℕ)) ^ ((q - 2) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        norm_num [mul_div_cancel₀]
      have hsq : HasDerivAt (fun s => ‖W s‖ ^ 2) (2 * ⟪W t, Y⟫) t := by
        convert (hasStrictFDerivAt_norm_sq (W t)).hasFDerivAt.comp_hasDerivAt t (hw t) using 1
        · rfl
        · rw [two_nsmul, add_apply, innerSL_apply_apply, two_mul]
      have hr := hsq.rpow_const (p := (q - 2) / 2) (Or.inl (pow_ne_zero _ hn))
      have hi : HasDerivAt (fun s => ⟪W s, Y⟫) (‖Y‖ ^ 2) t := by
        convert (innerSL ℝ Y).hasFDerivAt.comp_hasDerivAt t (hw t) using 1
        · funext s
          simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
        · exact (real_inner_self_eq_norm_sq Y).symm
      have hp := (hr.const_mul q).mul hi
      simp_rw [← hs] at hp
      convert hp using 1
      simp only [k]
      have hpow : (‖W t‖ ^ (2 : ℕ)) ^ ((q - 2) / 2 - 1) = ‖W t‖ ^ (q - 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
        rw [show (2 : ℝ) * ((q - 2) / 2 - 1) = q - 4 by ring]
      rw [hpow]
      ring
  have hk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      k t ≤ q * (q - 1) * (‖X‖ + ‖Y‖) ^ (q - 2) * ‖Y‖ ^ 2 := by
    have hW : ‖W t‖ ≤ ‖X‖ + ‖Y‖ := by
      refine (norm_add_le ..).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith only [ht.2, norm_nonneg Y]
    have hinner := abs_real_inner_le_norm (W t) Y
    have hinner₂ : ⟪W t, Y⟫ ^ 2 ≤ ‖W t‖ ^ 2 * ‖Y‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs ⟪W t, Y⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) hinner _
    have hterm : ‖W t‖ ^ (q - 4) * ⟪W t, Y⟫ ^ 2 ≤ ‖W t‖ ^ (q - 2) * ‖Y‖ ^ 2 := by
      by_cases hz : W t = 0
      · simp only [hz, inner_zero_left, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
        positivity
      refine (mul_le_mul_of_nonneg_left hinner₂ (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hz)]
      norm_num
      left
      congr 1
      ring
    calc
      k t ≤ q * (q - 1) * ‖W t‖ ^ (q - 2) * ‖Y‖ ^ 2 := by
        dsimp only [k]
        nlinarith only [mul_le_mul_of_nonneg_left hterm (show 0 ≤ q * (q - 2) by positivity)]
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hW (by linarith))
            (mul_nonneg (by linarith : 0 ≤ q) (by linarith : 0 ≤ q - 1))) (sq_nonneg _)
  simpa only [f, g, W, zero_smul, one_smul, add_zero] using taylor_le_of_second_deriv hf hg hk

private noncomputable def eulerCoords (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 fun p => A p.1 p.2

private theorem norm_eulerCoords (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖eulerCoords A‖ = frobNorm A := by
  rw [EuclideanSpace.norm_eq, frobNorm, frob_eq_sum_entries]
  simp only [eulerCoords, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  simp only [pow_two]

/-- Symmetric Taylor estimate. The linear terms cancel when the perturbation has a symmetric law. -/
theorem frobNorm_rpow_add_sub_le {d : ℕ} {q : ℝ} (hq : 2 ≤ q)
    (X Y : Matrix (Fin d) (Fin d) ℝ) :
    (frobNorm (X + Y) ^ q + frobNorm (X - Y) ^ q) / 2 ≤ frobNorm X ^ q +
      q * (q - 1) / 2 * (frobNorm X + frobNorm Y) ^ (q - 2) * frobNorm Y ^ 2 := by
  obtain hq | rfl := hq.lt_or_eq'
  · have h₁ := norm_rpow_line_le hq (eulerCoords X) (eulerCoords Y)
    have h₂ := norm_rpow_line_le hq (eulerCoords X) (-eulerCoords Y)
    have hadd : eulerCoords X + eulerCoords Y = eulerCoords (X + Y) := rfl
    have hsub : eulerCoords X + -eulerCoords Y = eulerCoords (X - Y) := by
      rw [← sub_eq_add_neg]
      rfl
    rw [hadd] at h₁
    rw [hsub, norm_neg, inner_neg_right] at h₂
    simp only [norm_eulerCoords] at h₁ h₂
    linarith only [h₁, h₂]
  · have hh := parallelogram_law_with_norm ℝ (eulerCoords X) (eulerCoords Y)
    change ‖eulerCoords (X + Y)‖ ^ (2 : ℕ) + ‖eulerCoords (X - Y)‖ ^ (2 : ℕ) =
      _ at hh
    simp only [norm_eulerCoords] at hh
    norm_num [Real.rpow_two, hh]

end MatrixChaos
