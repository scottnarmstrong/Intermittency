module

public import AnomalousScaling.Proof.Recurrence.Vector
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Localized power estimates for *The multifractal structure*, §6.1

The power and its gradient factor are expanded on balls avoiding zero.
Outside those balls the power increment is controlled by a first-order bound.
-/

public section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace AnomalousScaling.Step

open AnomalousScaling.Proof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem step_hasFDerivAt_norm_rpow (p : ℝ) (x : E) (hx : 0 < ‖x‖) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ p) ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := p / 2)
    (Or.inl (pow_ne_zero 2 hx.ne')) using 0;
    simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul];
    ring_nf

private theorem step_vectorPower_fderiv {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (x : E) (hx : 0 < ‖x‖) :
    ∃ D : E →L[ℝ] E, HasFDerivAt (recurrenceVectorPower p) D x ∧
      ‖D‖ ≤ 2 * ‖x‖ ^ (p - 2) := by
  let q := p - 2
  let L := (q * ‖x‖ ^ (q - 2)) • innerSL ℝ x
  let D := ‖x‖ ^ q • ContinuousLinearMap.id ℝ E + L.smulRight x
  refine ⟨D, (step_hasFDerivAt_norm_rpow q x hx).smul (hasFDerivAt_id x), ?_⟩
  have hL : ‖L.smulRight x‖ = |q| * ‖x‖ ^ q := by
    dsimp only [L]
    rw [norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), innerSL_apply_norm,
      mul_assoc, mul_assoc, ← pow_two, ← Real.rpow_natCast, ← Real.rpow_add hx]
    norm_num
  have hId : ‖‖x‖ ^ q • ContinuousLinearMap.id ℝ E‖ ≤ ‖x‖ ^ q := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hq : |q| ≤ 1 := abs_le.mpr ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  refine (norm_add_le _ _).trans ((add_le_add hId hL.le).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg (norm_nonneg x) q)]

private theorem step_rpow_le_of_div_le {p a b k : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (ha : 0 < a) (hk : 1 ≤ k) (hab : a / k ≤ b) :
    b ^ (p - 2) ≤ k * a ^ (p - 2) := by
  have hk₀ : 0 < k := by linarith
  calc
    _ ≤ (a / k) ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos (div_pos ha hk₀) hab (sub_nonpos.mpr hp₂)
    _ = a ^ (p - 2) * k ^ (2 - p) := by
      rw [Real.div_rpow ha.le hk₀.le, div_eq_mul_inv, ← Real.rpow_neg hk₀.le, neg_sub]
    _ ≤ _ := by
      have h := Real.rpow_le_rpow_of_exponent_le hk (show 2 - p ≤ 1 by linarith)
      rw [Real.rpow_one] at h
      rw [mul_comm k]
      exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha.le _)

private theorem step_norm_vectorPower_sub_le {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (x v : E) (hx : 0 < ‖x‖) (hv : ‖v‖ ≤ ‖x‖ / 2) :
    ‖recurrenceVectorPower p (x + v) - recurrenceVectorPower p x‖ ≤
      4 * ‖x‖ ^ (p - 2) * ‖v‖ := by
  let B := Metric.closedBall x (‖x‖ / 2)
  have hlo (y : E) (hy : y ∈ B) : ‖x‖ / 2 ≤ ‖y‖ := by
    have h := norm_sub_norm_le x y
    have hdist : ‖x - y‖ ≤ ‖x‖ / 2 := by
      simpa only [B, Metric.mem_closedBall, dist_comm y x, dist_eq_norm] using hy
    linarith only [h, hdist]
  have h := (convex_closedBall x (‖x‖ / 2)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := recurrenceVectorPower p) (C := 4 * ‖x‖ ^ (p - 2))
    (fun y hy ↦ by
      obtain ⟨D, hD, _⟩ := step_vectorPower_fderiv hp hp₂ y (by linarith only [hx, hlo y hy])
      exact hD.differentiableAt)
    (fun y hy ↦ by
      obtain ⟨D, hD, hb⟩ := step_vectorPower_fderiv hp hp₂ y (by linarith only [hx, hlo y hy])
      rw [hD.fderiv]
      have hpow := step_rpow_le_of_div_le hp hp₂ hx (by norm_num) (hlo y hy)
      linarith only [hb, hpow])
    (Metric.mem_closedBall_self (show 0 ≤ ‖x‖ / 2 by positivity))
    (show x + v ∈ B by simpa only [B, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  simpa only [add_sub_cancel_left] using h

/-- The power increment, including the norm case at order one. -/
theorem abs_step_rpow_sub_le {p : ℝ} (hp : 1 ≤ p) (x v : E) :
    |‖x + v‖ ^ p - ‖x‖ ^ p| ≤ p * (‖x‖ + ‖v‖) ^ (p - 1) * ‖v‖ := by
  rcases hp.eq_or_lt with rfl | hp'
  · simpa only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul] using
      (abs_norm_sub_norm_le (x + v) x).trans_eq (congrArg norm (add_sub_cancel_left x v))
  let R := ‖x‖ + ‖v‖
  have h := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := fun z : E ↦ ‖z‖ ^ p) (C := p * R ^ (p - 1))
    (fun z _ ↦ (hasFDerivAt_norm_rpow z hp').differentiableAt)
    (fun z hz ↦ by
      have hz' : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      rw [norm_fderiv_norm_id_rpow z hp']
      gcongr)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using
      le_add_of_nonneg_right (a := ‖x‖) (norm_nonneg v))
    (by simpa only [Metric.mem_closedBall, dist_zero_right, R] using norm_add_le x v)
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using h

/-- Taylor's bound on the half-ball about a nonzero vector, also at order one. -/
theorem abs_step_rpow_taylor_local {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (x v : E) (hx : 0 < ‖x‖) (hv : ‖v‖ ≤ ‖x‖ / 2) :
    |‖x + v‖ ^ p - ‖x‖ ^ p - p * inner ℝ (recurrenceVectorPower p x) v| ≤
      8 * ‖x‖ ^ (p - 2) * ‖v‖ ^ 2 := by
  let G (t : ℝ) := ‖x + t • v‖ ^ p - ‖x‖ ^ p - t * (p * inner ℝ (recurrenceVectorPower p x) v)
  let dG (t : ℝ) := p * inner ℝ (recurrenceVectorPower p (x + t • v) - recurrenceVectorPower p x) v
  have htV (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖t • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hG (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt G (dG t) (Set.Icc 0 1) t := by
    have hnorm := norm_sub_norm_le x (x + t • v)
    rw [show x - (x + t • v) = -(t • v) by abel, norm_neg] at hnorm
    have hpos : 0 < ‖x + t • v‖ := by linarith only [hnorm, htV t ht, hx, hv]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
    have h := (step_hasFDerivAt_norm_rpow p _ hpos).comp_hasDerivAt t hline
    apply HasDerivAt.hasDerivWithinAt
    refine ((h.sub_const _).sub ((hasDerivAt_id t).mul_const _)).congr_deriv ?_
    simp only [dG, recurrenceVectorPower, smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_sub_left, real_inner_smul_left]
    ring
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖dG t‖ ≤ 8 * ‖x‖ ^ (p - 2) * ‖v‖ ^ 2 := by
    have htv := htV t ⟨ht.1, ht.2.le⟩
    have hW := step_norm_vectorPower_sub_le hp hp₂ x (t • v) hx (htv.trans hv)
    dsimp only [dG]
    rw [norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ p), Real.norm_eq_abs, pow_two]
    calc
      _ ≤ p * (‖recurrenceVectorPower p (x + t • v) - recurrenceVectorPower p x‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by linarith)
      _ ≤ 2 * ((4 * ‖x‖ ^ (p - 2) * ‖v‖) * ‖v‖) := by
        have h := hW.trans (mul_le_mul_of_nonneg_left htv (by positivity))
        gcongr
      _ = _ := by ring
  simpa only [G, zero_smul, add_zero, sub_self, zero_mul, sub_zero, one_smul,
    one_mul, Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01' hG hbound

private theorem step_rpow_le_scale {q a b k : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ k) (hab : a ≤ k * b) :
    a ^ q ≤ k * b ^ q := by
  calc
    _ ≤ (k * b) ^ q := Real.rpow_le_rpow ha hab hq
    _ = k ^ q * b ^ q := Real.mul_rpow (by linarith) hb
    _ ≤ _ := by
      have h := Real.rpow_le_rpow_of_exponent_le hk hq₁
      rw [Real.rpow_one] at h
      gcongr

private theorem step_norm_vectorPower_le (p : ℝ) (x : E) :
    ‖recurrenceVectorPower p x‖ ≤ ‖x‖ ^ (p - 1) := by
  by_cases hx : x = 0
  · subst x
    simp only [recurrenceVectorPower, smul_zero, norm_zero]
    positivity
  rw [recurrenceVectorPower, norm_smul, Real.norm_of_nonneg (by positivity),
    ← Real.rpow_add_one (norm_ne_zero_iff.mpr hx)]
  ring_nf
  exact le_rfl

/-- A global bound for a first-order error with a nonnegative cutoff coefficient.
This applies on the exceptional event and when the base point can approach zero. -/
theorem abs_step_cutoff_error_le {p χ : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hχ₀ : 0 ≤ χ) (x z s : E) :
    |‖x + s‖ ^ p - ‖x‖ ^ p - p * χ * inner ℝ (recurrenceVectorPower p z) s| ≤
      2 * ((‖x‖ ^ (p - 1) + χ * ‖z‖ ^ (p - 1)) * ‖s‖ + ‖s‖ ^ p) := by
  have hp₀ : 0 ≤ p := by linarith
  have hadd := Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg s)
    (show 0 ≤ p - 1 by linarith) (show p - 1 ≤ 1 by linarith)
  have hs : ‖s‖ ^ (p - 1) * ‖s‖ = ‖s‖ ^ p := by
    rw [← Real.rpow_add_one' (norm_nonneg s) (show p - 1 + 1 ≠ 0 by linarith),
      sub_add_cancel]
  have hi := (abs_real_inner_le_norm (recurrenceVectorPower p z) s).trans
    (mul_le_mul_of_nonneg_right (step_norm_vectorPower_le p z) (norm_nonneg s))
  calc
    _ ≤ |‖x + s‖ ^ p - ‖x‖ ^ p| + |p * χ * inner ℝ (recurrenceVectorPower p z) s| :=
      abs_sub _ _
    _ ≤ p * ((‖x‖ + ‖s‖) ^ (p - 1) * ‖s‖) + p * (χ * (‖z‖ ^ (p - 1) * ‖s‖)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp₀, abs_of_nonneg hχ₀, mul_assoc]
      exact add_le_add (by simpa only [mul_assoc] using abs_step_rpow_sub_le hp x s)
        (by gcongr)
    _ ≤ 2 * ((‖x‖ ^ (p - 1) + χ * ‖z‖ ^ (p - 1)) * ‖s‖ + ‖s‖ ^ p) := by
      have h := mul_le_mul_of_nonneg_right hadd (norm_nonneg s)
      rw [add_mul, hs] at h
      calc
        _ ≤ 2 * (‖x‖ ^ (p - 1) * ‖s‖ + ‖s‖ ^ p) +
            2 * (χ * (‖z‖ ^ (p - 1) * ‖s‖)) := by gcongr
        _ = _ := by ring

private theorem abs_step_rpow_taylor {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (x v : E) (hx : 0 < ‖x‖) :
    |‖x + v‖ ^ p - ‖x‖ ^ p - p * inner ℝ (recurrenceVectorPower p x) v| ≤
      20 * ‖x‖ ^ (p - 2) * ‖v‖ ^ 2 := by
  by_cases hv : ‖v‖ ≤ ‖x‖ / 2
  · exact (abs_step_rpow_taylor_local hp hp₂ x v hx hv).trans (by gcongr; norm_num)
  have hscale := step_rpow_le_scale (show 0 ≤ p - 1 by linarith)
    (show p - 1 ≤ 1 by linarith) (norm_nonneg x) (norm_nonneg v)
    (show (1 : ℝ) ≤ 2 by norm_num) (show ‖x‖ ≤ 2 * ‖v‖ by linarith)
  have hm : ‖v‖ ^ (p - 1) * ‖v‖ = ‖v‖ ^ p := by
    rw [← Real.rpow_add_one' (norm_nonneg v) (show p - 1 + 1 ≠ 0 by linarith), sub_add_cancel]
  have hvp : ‖v‖ ^ p = ‖v‖ ^ (p - 2) * ‖v‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (show 0 < ‖v‖ by linarith),
      show p - 2 + ((2 : ℕ) : ℝ) = p by push_cast; ring]
  calc
    _ ≤ 2 * ((‖x‖ ^ (p - 1) + ‖x‖ ^ (p - 1)) * ‖v‖ + ‖v‖ ^ p) := by
      simpa only [mul_one, one_mul] using
        abs_step_cutoff_error_le hp hp₂ zero_le_one x x v
    _ ≤ 2 * ((2 * ‖v‖ ^ (p - 1) + 2 * ‖v‖ ^ (p - 1)) * ‖v‖ + ‖v‖ ^ p) := by gcongr
    _ = 10 * ‖v‖ ^ p := by rw [← hm]; ring
    _ ≤ _ := by
      rw [hvp]
      simp only [← mul_assoc]
      have h := step_rpow_le_of_div_le hp hp₂ hx (by norm_num : (1 : ℝ) ≤ 2)
        (le_of_not_ge hv)
      exact mul_le_mul_of_nonneg_right (by linarith only [h]) (sq_nonneg _)

/-- On the near-identity event with small relative remainder, the power error has
a quadratic cost in the multiplier and a mixed cost in the relative remainder. -/
theorem abs_step_cutoff_error_small {p σ : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (η z r s : E) (hσ : 0 ≤ σ) (hz : ‖η‖ / 2 ≤ ‖z‖)
    (hr : ‖r‖ ≤ ‖z‖ / 2) (hs : ‖s‖ ≤ ‖η‖ * σ) :
    |‖z + r + s‖ ^ p - ‖z + r‖ ^ p - p * inner ℝ (recurrenceVectorPower p z) s| ≤
      80 * ‖η‖ ^ p * σ ^ 2 + 16 * ‖η‖ ^ (p - 1) * ‖r‖ * σ := by
  by_cases hη : η = 0
  · have hs' : ‖s‖ ≤ 0 := by simpa only [hη, norm_zero, zero_mul] using hs
    have hs₀ : s = 0 := norm_eq_zero.mp (le_antisymm hs' (norm_nonneg s))
    simp only [hs₀, add_zero, sub_self, inner_zero_right, mul_zero, abs_zero]
    positivity
  have hη₀ := norm_pos_iff.mpr hη
  have hz₀ : 0 < ‖z‖ := by linarith
  have hlo := norm_sub_norm_le z (z + r)
  rw [show z - (z + r) = -r by abel, norm_neg] at hlo
  have hζ : ‖η‖ / 4 ≤ ‖z + r‖ := by linarith only [hz, hr, hlo]
  have hζ₀ : 0 < ‖z + r‖ := by linarith
  have hζpow := step_rpow_le_of_div_le hp hp₂ hη₀ (by norm_num) hζ
  have hzpow := step_rpow_le_of_div_le hp hp₂ hη₀ (by norm_num) hz
  have hT := abs_step_rpow_taylor hp hp₂ (z + r) s hζ₀
  have hU := step_norm_vectorPower_sub_le hp hp₂ z r hz₀ hr
  have hI := abs_real_inner_le_norm (recurrenceVectorPower p (z + r) - recurrenceVectorPower p z) s
  rw [show ‖z + r + s‖ ^ p - ‖z + r‖ ^ p - p * inner ℝ (recurrenceVectorPower p z) s =
    (‖z + r + s‖ ^ p - ‖z + r‖ ^ p - p * inner ℝ (recurrenceVectorPower p (z + r)) s) +
      p * inner ℝ (recurrenceVectorPower p (z + r) - recurrenceVectorPower p z) s by
    rw [inner_sub_left]; ring]
  have hp₀ : 0 ≤ p := by linarith
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine hT.trans ?_
    calc
      _ ≤ 20 * (4 * ‖η‖ ^ (p - 2)) * (‖η‖ * σ) ^ 2 := by gcongr
      _ = _ := by
        rw [show ‖η‖ ^ p = ‖η‖ ^ (p - 2) * ‖η‖ ^ 2 by
          rw [← Real.rpow_natCast, ← Real.rpow_add hη₀]
          congr 1
          norm_num]
        ring
  · rw [abs_mul, abs_of_nonneg hp₀]
    calc
      _ ≤ 2 * ((4 * (2 * ‖η‖ ^ (p - 2)) * ‖r‖) * (‖η‖ * σ)) := by
        have hU' : ‖recurrenceVectorPower p (z + r) - recurrenceVectorPower p z‖ ≤
            4 * (2 * ‖η‖ ^ (p - 2)) * ‖r‖ := hU.trans (by gcongr)
        refine (mul_le_mul_of_nonneg_left hI hp₀).trans ?_
        gcongr
      _ = _ := by
        rw [show ‖η‖ ^ (p - 1) = ‖η‖ ^ (p - 2) * ‖η‖ by
          rw [← Real.rpow_add_one hη₀.ne']
          congr 1
          ring]
        ring

/-- On the near-identity event with large relative remainder, both the power
increment and the linear test are paid for by the weighted remainder moments. -/
theorem abs_step_cutoff_error_large {p σ : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (η z r s : E) (hσ : 0 ≤ σ) (hz : ‖η‖ / 2 ≤ ‖z‖)
    (hr : ‖z‖ / 2 ≤ ‖r‖) (hs : ‖s‖ ≤ ‖η‖ * σ) :
    |‖z + r + s‖ ^ p - ‖z + r‖ ^ p - p * inner ℝ (recurrenceVectorPower p z) s| ≤
      40 * ‖r‖ ^ p * (σ + σ ^ p) := by
  have hzr : ‖z‖ ≤ 2 * ‖r‖ := by linarith
  have hζr : ‖z + r‖ ≤ 3 * ‖r‖ := (norm_add_le z r).trans (by linarith)
  have hηr : ‖η‖ ≤ 4 * ‖r‖ := by linarith
  have hsr := hs.trans (mul_le_mul_of_nonneg_right hηr hσ)
  have hp₀ : 0 ≤ p := by linarith
  have hp₁ : 0 ≤ p - 1 := by linarith
  have hp₁₂ : p - 1 ≤ 1 := by linarith
  have hζpow := step_rpow_le_scale hp₁ hp₁₂ (norm_nonneg _) (norm_nonneg _)
    (by norm_num : (1 : ℝ) ≤ 3) hζr
  have hzpow := step_rpow_le_scale hp₁ hp₁₂ (norm_nonneg _) (norm_nonneg _)
    (by norm_num : (1 : ℝ) ≤ 2) hzr
  have hfour : (4 : ℝ) ^ p ≤ 16 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp₂).trans (by norm_num)
  have hs_pow : ‖s‖ ^ p ≤ 16 * ‖r‖ ^ p * σ ^ p := by
    refine (Real.rpow_le_rpow (norm_nonneg _) hsr hp₀).trans ?_
    rw [Real.mul_rpow (by positivity) hσ, Real.mul_rpow (by norm_num) (norm_nonneg _)]
    gcongr
  calc
    _ ≤ 2 * ((‖z + r‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖s‖ + ‖s‖ ^ p) := by
      simpa only [mul_one, one_mul] using
        abs_step_cutoff_error_le hp hp₂ zero_le_one (z + r) z s
    _ ≤ 2 * ((3 * ‖r‖ ^ (p - 1) + 2 * ‖r‖ ^ (p - 1)) * (4 * ‖r‖ * σ) +
        16 * ‖r‖ ^ p * σ ^ p) := by gcongr
    _ = 40 * ‖r‖ ^ p * σ + 32 * ‖r‖ ^ p * σ ^ p := by
      rw [show ‖r‖ ^ p = ‖r‖ ^ (p - 1) * ‖r‖ by
        rw [← Real.rpow_add_one' (norm_nonneg r) (show p - 1 + 1 ≠ 0 by linarith),
          sub_add_cancel]]
      ring
    _ ≤ _ := by rw [mul_add]; gcongr; norm_num

end AnomalousScaling.Step
