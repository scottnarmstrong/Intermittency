module

public import SpontaneousStochasticity.ABKHomogenization.ActiveScale
public import SpontaneousStochasticity.Frozen.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.ABKHomogenization.Relative
import SpontaneousStochasticity.Iterate.Ratio
import Mathlib.Tactic.Linarith

/-! # The uniform diffusivity ratio -/

public section

namespace SpontaneousStochasticity.Iterate

open ABKHomogenization MeasureTheory

private theorem rate_profile_sq (gamma cstar : ℝ) (hg : 0 < gamma) (hc : 0 < cstar)
    (m : ℤ) :
    (Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (m : ℝ))) ^ 2 =
      cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (m : ℝ)) := by
  rw [mul_pow, Real.sq_sqrt (div_nonneg hc.le hg.le), div_eq_mul_inv,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3) _ 2]
  congr 2
  push_cast
  ring

private theorem rate_profile_bounds {nu A T : ℝ} (hnu : 0 < nu) (hA : 0 ≤ A)
    (hT : 1 ≤ T) (hlo : nu * T ≤ max nu A) (hhi : A ≤ 12 * nu * T) :
    nu * T ≤ Real.sqrt (nu ^ 2 + A ^ 2) ∧
      Real.sqrt (nu ^ 2 + A ^ 2) ≤ 13 * nu * T := by
  have hn := Real.le_sqrt_of_sq_le (show nu ^ 2 ≤ nu ^ 2 + A ^ 2 from
    le_add_of_nonneg_right (sq_nonneg A))
  have ha := Real.le_sqrt_of_sq_le (show A ^ 2 ≤ nu ^ 2 + A ^ 2 from
    le_add_of_nonneg_left (sq_nonneg nu))
  refine ⟨hlo.trans (max_le hn ha), ?_⟩
  have hsum : Real.sqrt (nu ^ 2 + A ^ 2) ≤ nu + A := by
    apply (Real.sqrt_le_iff).2
    exact ⟨add_nonneg hnu.le hA, by nlinarith only [mul_nonneg hnu.le hA]⟩
  have hnT : nu ≤ nu * T := le_mul_of_one_le_right hnu.le hT
  linarith only [hsum, hnT, hhi]

/-- The two-sided estimate at and around the activation scale, uniformly in
the shell law and viscosity. -/
theorem rate_effectiveDiffusivity_ratio (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma), gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : Set.Ioi (0 : ℝ)) (m : ℤ),
          let D : Set.Ioi (0 : ℝ) := ⟨Real.sqrt (cstar / gamma), Real.sqrt_pos.2 (div_pos hc hg)⟩
          let a := activeScale D ⟨gamma, hg⟩ nu
          let T := (3 : ℝ) ^ (gamma * (max (m - a) 0 : ℤ))
          (2 / 3) * T ≤ (effectiveDiffusivity P hP m nu : ℝ) / nu.1 ∧
            (effectiveDiffusivity P hP m nu : ℝ) / nu.1 ≤ C * T := by
  obtain ⟨g0, K, hg0, hg032, _, hrel⟩ := effectiveDiffusivity_relative d cstar hc
  refine ⟨g0, 26, hg0, hg032, by norm_num, ?_⟩
  intro gamma hg hgam P hP nu m D a T
  have hnu : 0 < (nu : ℝ) := nu.2
  let A (j : ℤ) := D.1 * (3 : ℝ) ^ (gamma * (j : ℝ))
  have hA (j : ℤ) : 0 ≤ A j := mul_nonneg D.2.le (Real.rpow_nonneg (by norm_num) _)
  have hAt := (activeScale_characterization D ⟨gamma, hg⟩ nu a).mp rfl
  change A (a - 1) < 4 * nu.1 ∧ 4 * nu.1 ≤ A a at hAt
  have h3 : (3 : ℝ) ^ gamma ≤ 3 := by
    calc
      _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (hgam.trans (hg032.trans (by norm_num)))
      _ = _ := Real.rpow_one _
  have ha12 : A a ≤ 12 * nu.1 := by
    have hstep : A a = (3 : ℝ) ^ gamma * A (a - 1) := by
      have he := rate_inviscid_profile D.1 gamma (a - 1) a
      rwa [show a - (a - 1) = 1 by omega, Int.cast_one, mul_one] at he
    rw [hstep]
    calc
      _ ≤ 3 * A (a - 1) := mul_le_mul_of_nonneg_right h3 (hA _)
      _ ≤ _ := by linarith only [hAt.1]
  have hT : 1 ≤ T := Real.one_le_rpow (by norm_num)
    (mul_nonneg hg.le (by exact_mod_cast (le_max_right (m - a) (0 : ℤ))))
  have ⟨hmin, hmax⟩ : nu.1 * T ≤ max nu.1 (A m) ∧ A m ≤ 12 * nu.1 * T := by
    by_cases hm : a ≤ m
    · have hTm : T = (3 : ℝ) ^ (gamma * ((m - a : ℤ) : ℝ)) := by
        dsimp only [T]
        rw [max_eq_left (sub_nonneg.mpr hm)]
      have he : A m = T * A a := by rw [hTm]; exact rate_inviscid_profile D.1 gamma a m
      have hT0 := zero_le_one.trans hT
      constructor
      · apply le_max_of_le_right
        rw [he, mul_comm nu.1]
        exact mul_le_mul_of_nonneg_left (by linarith only [hAt.2, hnu]) hT0
      · rw [he, mul_comm T]
        exact mul_le_mul_of_nonneg_right ha12 hT0
    · have hTm : T = 1 := by
        dsimp only [T]
        rw [max_eq_right (by omega), Int.cast_zero, mul_zero, Real.rpow_zero]
      rw [hTm, mul_one, mul_one]
      have hAm : A m < 4 * nu.1 := by
        by_contra! h
        exact hm ((activeScale_le_iff D ⟨gamma, hg⟩ nu m).2 h)
      exact ⟨le_max_left _ _, by linarith only [hAm, hnu]⟩
  obtain ⟨hlo, hhi⟩ := rate_profile_bounds nu.2 (hA m) hT hmin hmax
  let s := (effectiveDiffusivity P hP m nu : ℝ)
  obtain ⟨hε, happrox⟩ := hrel gamma hg hgam P hP
  have hs : 0 < s := (effectiveDiffusivity P hP m nu).2
  have herror := (happrox m nu).trans (mul_le_mul_of_nonneg_right hε hs.le)
  rw [← rate_profile_sq gamma cstar hg hc m] at herror
  change |s - Real.sqrt (nu.1 ^ 2 + A m ^ 2)| ≤ 1 / 3 * s at herror
  obtain ⟨hl, hu⟩ := abs_le.mp herror
  change 2 / 3 * T ≤ s / nu.1 ∧ s / nu.1 ≤ 26 * T
  rw [le_div_iff₀ nu.2, div_le_iff₀ nu.2]
  constructor <;> linarith only [hl, hu, hlo, hhi, hs]

end SpontaneousStochasticity.Iterate
