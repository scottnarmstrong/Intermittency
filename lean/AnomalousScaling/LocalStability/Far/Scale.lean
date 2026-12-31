module

public import AnomalousScaling.LocalStability.Defs.Region
import Mathlib.Tactic.Ring

/-!
# Scale arithmetic for the far adjoint

The volume ratios in the sum at AZ `sections/12-local-stability.tex:386`
have been evaluated explicitly in terms of the scale differences.
-/

public section

open AnomalousScaling.LocalStability.Whitney

namespace AnomalousScaling.LocalStability

/-- Summing the volume-ratio terms in (12:386) gives the right-hand side of
`e.loc.farbound`, with the offset-dependent constant made explicit. -/
theorem loc_far_scale_sum_le (d : ℕ) (hd : 2 ≤ d) {γ F : ℝ} (hγ : 0 ≤ γ)
    (hF : 0 ≤ F) {L' L : ℤ} (hspan : farOffset d + 3 ≤ L - L') :
    let a := farScale d L'
    let t : ℝ := (L : ℝ) - L'
    (3 : ℝ) ^ (-(d : ℝ) * ((L : ℝ) - 1 - a) / 2) +
      Real.sqrt γ * F * ∑ l ∈ Finset.Icc a (L - 1),
        (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - l)) *
          (3 : ℝ) ^ (-(d : ℝ) * ((l : ℝ) - a) / 2) ≤
    (3 : ℝ) ^ ((d : ℝ) * ((farOffset d : ℝ) + 1) / 2) *
      ((3 : ℝ) ^ (-(d : ℝ) * t / 2) +
        Real.sqrt γ * (1 + t) * (3 : ℝ) ^ (-(1 - γ) * t) * F) := by
  intro a t
  have hoff : 0 ≤ farOffset d := by
    have hc : 0 ≤ ⌈Real.logb 3 (Real.sqrt d)⌉ := Int.ceil_nonneg
      (Real.logb_nonneg (by norm_num)
        (Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ d by omega))))
    unfold farOffset
    omega
  have hoffR : (0 : ℝ) ≤ farOffset d := by exact_mod_cast hoff
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (a : ℝ) = (L' : ℝ) + farOffset d := by simp [a, farScale]
  set K : ℝ := (3 : ℝ) ^ ((d : ℝ) * ((farOffset d : ℝ) + 1) / 2) with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg zero_le_three _
  have hout : (3 : ℝ) ^ (-(d : ℝ) * ((L : ℝ) - 1 - a) / 2) =
      K * (3 : ℝ) ^ (-(d : ℝ) * t / 2) := by
    rw [hK, ← Real.rpow_add three_pos, ha]
    congr 1
    dsimp [t]
    ring
  have hterm (l : ℤ) (hl : l ∈ Finset.Icc a (L - 1)) :
      (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - l)) *
          (3 : ℝ) ^ (-(d : ℝ) * ((l : ℝ) - a) / 2) ≤
      K * (3 : ℝ) ^ (-(1 - γ) * t) := by
    have hlR : (a : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.1 hl).1
    have hdecay : 1 - γ ≤ (d : ℝ) / 2 := by linarith only [hdR, hγ]
    have h1 := mul_nonneg (sub_nonneg.2 hdecay) (sub_nonneg.2 hlR)
    have h2 := mul_nonneg (sub_nonneg.2 hdecay) hoffR
    rw [hK, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    dsimp [t]
    linarith only [h1, h2, ha, hdR, show
      (1 - γ) * ((a : ℝ) - L') = (1 - γ) * (farOffset d : ℝ) by rw [ha]; ring]
  have hcard : ((Finset.Icc a (L - 1)).card : ℝ) ≤ 1 + t := by
    have hle : a ≤ L - 1 + 1 := by dsimp [a, farScale]; omega
    have h := Int.card_Icc_of_le a (L - 1) hle
    have h' : (↑(Finset.Icc a (L - 1)).card : ℝ) = ((L : ℝ) - a) := by
      exact_mod_cast (show ((Finset.Icc a (L - 1)).card : ℤ) = L - a by omega)
    rw [h', ha]
    dsimp [t]
    linarith only [hoffR]
  have hsum : (∑ l ∈ Finset.Icc a (L - 1),
      (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - l)) *
        (3 : ℝ) ^ (-(d : ℝ) * ((l : ℝ) - a) / 2)) ≤
      (1 + t) * (K * (3 : ℝ) ^ (-(1 - γ) * t)) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [hout]
  have h := mul_le_mul_of_nonneg_left hsum (mul_nonneg (Real.sqrt_nonneg γ) hF)
  refine (add_le_add_right h _).trans_eq ?_
  ring

end AnomalousScaling.LocalStability
