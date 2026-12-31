module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.MeanValue

/-! # The real-order vector power in the recurrence
-/

@[expose] public section

open Asymptotics ContinuousLinearMap Filter
open scoped Topology RealInnerProductSpace

namespace AnomalousScaling.Proof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector in the gradient of the (p)-th power of the norm. -/
noncomputable def recurrenceVectorPower (p : ℝ) (x : E) : E :=
  ‖x‖ ^ (p - 2) • x

theorem norm_recurrenceVectorPower {p : ℝ} (hp : 2 ≤ p) (x : E) :
    ‖recurrenceVectorPower p x‖ = ‖x‖ ^ (p - 1) := by
  rw [recurrenceVectorPower, norm_smul, Real.norm_of_nonneg (by positivity),
    ← Real.rpow_add_one' (norm_nonneg x) (show p - 2 + 1 ≠ 0 by linarith)]
  congr 1
  ring

private theorem recurrenceVectorPower_fderiv (p : ℝ) (hp : 2 ≤ p) (x : E) :
    ∃ D : E →L[ℝ] E, HasFDerivAt (recurrenceVectorPower p) D x ∧
        ‖D‖ ≤ (p - 1) * ‖x‖ ^ (p - 2) := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · refine ⟨ContinuousLinearMap.id ℝ E, ?_, ?_⟩
    · rw [show recurrenceVectorPower (E := E) 2 = id by
        funext y
        simp [recurrenceVectorPower]]
      exact hasFDerivAt_id x
    · norm_num
      exact ContinuousLinearMap.norm_id_le
  let q := p - 2
  have hq : 0 < q := sub_pos.mpr hp'
  by_cases hx : x = 0
  · subst x
    refine ⟨0, ?_, by rw [norm_zero]; exact mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)⟩
    have hsmall : (fun y : E ↦ ‖y‖ ^ q) =o[𝓝 (0 : E)] fun _ ↦ (1 : ℝ) := by
      refine (isLittleO_const_iff (by norm_num)).2 ?_
      simpa only [norm_zero, Real.zero_rpow hq.ne'] using
        (continuous_norm.continuousAt.rpow_const (x := (0 : E)) (Or.inr hq.le)).tendsto
    apply HasFDerivAt.of_isLittleO
    simpa only [recurrenceVectorPower, norm_zero, smul_zero, sub_zero, zero_apply, one_smul] using
      hsmall.smul_isBigO (isBigO_refl (fun y : E ↦ y) (𝓝 0))
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := q / 2)
    (Or.inl (pow_ne_zero 2 hx0.ne'))
  have hderiv : HasFDerivAt (fun y : E ↦ ‖y‖ ^ q)
      ((q * ‖x‖ ^ (q - 2)) • innerSL ℝ x) x := by
    have he (y : E) : (‖y‖ ^ 2) ^ (q / 2) = ‖y‖ ^ q := by
      rw [← Real.rpow_natCast_mul (norm_nonneg y)]
      congr 1
      push_cast
      ring
    simp_rw [he] at hsq
    rw [← Real.rpow_natCast_mul (norm_nonneg x),
      show ((2 : ℕ) : ℝ) * (q / 2 - 1) = q - 2 by push_cast; ring,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat,
      show q / 2 * ‖x‖ ^ (q - 2) * 2 = q * ‖x‖ ^ (q - 2) by ring] at hsq
    exact hsq
  let D := ‖x‖ ^ q • ContinuousLinearMap.id ℝ E +
    ((q * ‖x‖ ^ (q - 2)) • innerSL ℝ x).smulRight x
  refine ⟨D, ?_, ?_⟩
  · exact hderiv.smul (hasFDerivAt_id (𝕜 := ℝ) x)
  · have hrank : ‖((q * ‖x‖ ^ (q - 2)) • innerSL ℝ x).smulRight x‖ = q * ‖x‖ ^ q := by
      rw [norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm,
        mul_assoc, mul_assoc, ← pow_two, ← Real.rpow_natCast, ← Real.rpow_add hx0,
        show q - 2 + ((2 : ℕ) : ℝ) = q by push_cast; ring]
    have hid : ‖‖x‖ ^ q • ContinuousLinearMap.id ℝ E‖ ≤ ‖x‖ ^ q := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    exact (norm_add_le _ _).trans ((add_le_add hid hrank.le).trans_eq (by
      change ‖x‖ ^ q + q * ‖x‖ ^ q = (p - 1) * ‖x‖ ^ q
      dsimp [q]
      ring))

/-- The gradient factor is Lipschitz on each ball with the indicated radius-dependent constant. -/
theorem norm_recurrenceVectorPower_sub_le {p : ℝ} (hp : 2 ≤ p) (x y : E) :
    ‖recurrenceVectorPower p x - recurrenceVectorPower p y‖ ≤
      (p - 1) * (max ‖x‖ ‖y‖) ^ (p - 2) * ‖x - y‖ := by
  let R := max ‖x‖ ‖y‖
  have hconv : Convex ℝ (Metric.closedBall (0 : E) R) := convex_closedBall _ _
  refine hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ ?_ ?_
  · intro z _
    obtain ⟨D, hD, _⟩ := recurrenceVectorPower_fderiv p hp z
    exact hD.differentiableAt
  · intro z hz
    obtain ⟨D, hD, hDn⟩ := recurrenceVectorPower_fderiv p hp z
    rw [hD.fderiv]
    have hR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    refine hDn.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact Real.rpow_le_rpow (norm_nonneg z) hR (sub_nonneg.mpr hp)
  · simpa only [Metric.mem_closedBall, dist_zero_right] using (le_max_right ‖x‖ ‖y‖)
  · simpa only [Metric.mem_closedBall, dist_zero_right] using (le_max_left ‖x‖ ‖y‖)

/-- The first-order error from adding a perturbation. -/
theorem abs_recurrence_rpow_sub_le {p : ℝ} (hp : 2 ≤ p) (x v : E) :
    |‖x + v‖ ^ p - ‖x‖ ^ p| ≤ p * (‖x‖ + ‖v‖) ^ (p - 1) * ‖v‖ := by
  let R := ‖x‖ + ‖v‖
  have hp' : 1 < p := by linarith
  have hconv : Convex ℝ (Metric.closedBall (0 : E) R) := convex_closedBall _ _
  suffices ‖‖x + v‖ ^ p - ‖x‖ ^ p‖ ≤ p * R ^ (p - 1) * ‖x + v - x‖ by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using this
  refine hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ ↦ (hasFDerivAt_norm_rpow z hp').differentiableAt) ?_ ?_ ?_
  · intro z hz
    have hz' : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    rw [norm_fderiv_norm_id_rpow z hp']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg z) hz' (by linarith)) (by linarith)
  · simpa only [Metric.mem_closedBall, dist_zero_right] using le_add_of_nonneg_right (norm_nonneg v)
  · simpa only [Metric.mem_closedBall, dist_zero_right] using norm_add_le x v

/-- A Taylor bound for the (p)-th power of the norm, uniform in real (p ≥ 2). -/
theorem abs_recurrence_rpow_taylor_le {p : ℝ} (hp : 2 ≤ p) (x v : E) :
    |‖x + v‖ ^ p - ‖x‖ ^ p - p * inner ℝ (recurrenceVectorPower p x) v| ≤
      p * (p - 1) * (‖x‖ + ‖v‖) ^ (p - 2) * ‖v‖ ^ 2 := by
  have hpm : 0 ≤ p - 1 := by linarith
  let R := ‖x‖ + ‖v‖
  let G (t : ℝ) := ‖x + t • v‖ ^ p - ‖x‖ ^ p - t * (p * inner ℝ (recurrenceVectorPower p x) v)
  let dG (t : ℝ) := p * inner ℝ (recurrenceVectorPower p (x + t • v) - recurrenceVectorPower p x) v
  have hG (t : ℝ) : HasDerivAt G (dG t) t := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
    have h := (hasFDerivAt_norm_rpow (x + t • v) (show 1 < p by linarith)).comp_hasDerivAt t hline
    refine ((h.sub_const _).sub ((hasDerivAt_id t).mul_const _)).congr_deriv ?_
    simp only [dG, recurrenceVectorPower, smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_sub_left, real_inner_smul_left]
    ring
  have bound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖dG t‖ ≤ p * (p - 1) * R ^ (p - 2) * ‖v‖ ^ 2 := by
    have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2.le
    have hv : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht'
    have hR : max ‖x + t • v‖ ‖x‖ ≤ R := max_le
      ((norm_add_le _ _).trans (add_le_add le_rfl hv)) (le_add_of_nonneg_right (norm_nonneg _))
    let W := recurrenceVectorPower p (x + t • v) - recurrenceVectorPower p x
    have hW : ‖W‖ ≤ (p - 1) * R ^ (p - 2) * ‖v‖ := by
      refine (norm_recurrenceVectorPower_sub_le hp (x + t • v) x).trans ?_
      rw [add_sub_cancel_left]
      gcongr
    have hp0 : 0 ≤ p := by linarith
    calc
      ‖dG t‖ = p * |inner ℝ W v| := by
        simp only [Real.norm_eq_abs, dG, abs_mul, abs_of_nonneg hp0, W]
      _ ≤ p * (‖W‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hp0
      _ ≤ _ := by
        rw [pow_two]
        calc p * (‖W‖ * ‖v‖) ≤ p * (((p - 1) * R ^ (p - 2) * ‖v‖) * ‖v‖) := by
              gcongr
            _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := G) (f' := dG)
    (fun t _ ↦ (hG t).hasDerivWithinAt) bound 1 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  simpa only [G, zero_smul, add_zero, sub_self, zero_mul, sub_zero, one_smul,
    one_mul, mul_one, Real.norm_eq_abs] using h

end AnomalousScaling.Proof
