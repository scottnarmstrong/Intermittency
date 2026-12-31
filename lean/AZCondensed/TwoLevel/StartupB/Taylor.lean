module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import AZCondensed.Slopes.Real.RadialDerivative
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.MeanValue

/-! # Vector Taylor expansion on the top comparison segment

Adapted from `AnomalousScaling/Proof/Recurrence/Vector.lean`.
-/

public section

namespace AZCondensed.TwoLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem radial_sub_bound {p : ℝ} (hp : 2 ≤ p) (x y : E) :
    ‖‖x‖ ^ (p - 2) • x - ‖y‖ ^ (p - 2) • y‖ ≤
      (p - 1) * (max ‖x‖ ‖y‖) ^ (p - 2) * ‖x - y‖ := by
  let R := max ‖x‖ ‖y‖
  refine (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ ↦ (Slopes.norm_fderiv_radial_rpow_smul_le hp z).1) ?_ ?_ ?_
  · intro z hz
    have hz' : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    exact (Slopes.norm_fderiv_radial_rpow_smul_le hp z).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg z) hz' (sub_nonneg.mpr hp))
        (by linarith))
  · simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_right ‖x‖ ‖y‖
  · simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_left ‖x‖ ‖y‖

/-- Section 8.1 (taylor). The observation segment stays within distance Y of its expansion centre a,
and the linear approximation about a has the indicated quadratic error. -/
theorem top_vector_taylor {p : ℝ} (hp : 2 ≤ p) (a ρ β : E) :
    let w := a + ρ
    let Y := ‖ρ‖ + ‖β‖
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w + t • β - a‖ ≤ Y) ∧
    (∀ v : E, DifferentiableAt ℝ (fun x : E ↦ ‖x‖ ^ (p - 2) • x) v ∧
      ‖fderiv ℝ (fun x : E ↦ ‖x‖ ^ (p - 2) • x) v‖ ≤ (p - 1) * ‖v‖ ^ (p - 2)) ∧
      |‖w + β‖ ^ p - ‖w‖ ^ p - p * ‖a‖ ^ (p - 2) * inner ℝ a β| ≤
        p ^ 2 * (‖a‖ + Y) ^ (p - 2) * Y ^ 2 := by
  dsimp only
  let w := a + ρ
  let Y := ‖ρ‖ + ‖β‖
  change (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w + t • β - a‖ ≤ Y) ∧ _
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖w + t • β - a‖ ≤ Y := by
    rw [show w + t • β - a = ρ + t • β by dsimp [w]; abel]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg β) ht.2
  refine ⟨hseg, Slopes.norm_fderiv_radial_rpow_smul_le hp, ?_⟩
  let G (t : ℝ) := ‖w + t • β‖ ^ p - ‖w‖ ^ p - t * (p * ‖a‖ ^ (p - 2) * inner ℝ a β)
  let dG (t : ℝ) := p * inner ℝ (‖w + t • β‖ ^ (p - 2) • (w + t • β) - ‖a‖ ^ (p - 2) • a) β
  have hG (t : ℝ) : HasDerivAt G (dG t) t := by
    have hline : HasDerivAt (fun t : ℝ ↦ w + t • β) β t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const β).const_add w
    have h := (hasFDerivAt_norm_rpow (w + t • β) (show 1 < p by linarith)).comp_hasDerivAt t hline
    refine ((h.sub_const _).sub ((hasDerivAt_id t).mul_const _)).congr_deriv ?_
    simp only [dG, smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_sub_left, real_inner_smul_left]
    ring
  have hY : 0 ≤ Y := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb : ‖β‖ ≤ Y := le_add_of_nonneg_left (norm_nonneg _)
  have bound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖dG t‖ ≤ p ^ 2 * (‖a‖ + Y) ^ (p - 2) * Y ^ 2 := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hd := hseg t ht'
    have hR : max ‖w + t • β‖ ‖a‖ ≤ ‖a‖ + Y := max_le
      (calc ‖w + t • β‖ = ‖w + t • β - a + a‖ := by rw [sub_add_cancel]
         _ ≤ ‖w + t • β - a‖ + ‖a‖ := norm_add_le _ _
         _ ≤ ‖a‖ + Y := by linarith only [hd]) (le_add_of_nonneg_right hY)
    let V := ‖w + t • β‖ ^ (p - 2) • (w + t • β) - ‖a‖ ^ (p - 2) • a
    have hV : ‖V‖ ≤ p * (‖a‖ + Y) ^ (p - 2) * Y := by
      refine (radial_sub_bound hp (w + t • β) a).trans ?_
      gcongr
      linarith
    have hp0 : 0 ≤ p := by linarith
    calc
      ‖dG t‖ = p * |inner ℝ V β| := by
        simp only [Real.norm_eq_abs, dG, abs_mul, abs_of_nonneg hp0, V]
      _ ≤ p * (‖V‖ * ‖β‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hp0
      _ ≤ p * ((p * (‖a‖ + Y) ^ (p - 2) * Y) * Y) := by gcongr
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := G) (f' := dG)
    (fun t _ ↦ (hG t).hasDerivWithinAt) bound 1 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  simpa only [G, zero_smul, add_zero, sub_self, zero_mul, sub_zero, one_smul,
    one_mul, mul_one, Real.norm_eq_abs, w, Y] using h

end AZCondensed.TwoLevel
