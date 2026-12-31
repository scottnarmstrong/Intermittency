module

public import SpontaneousStochasticity.Interfaces.Tight
public import Algsuperdiff.Section5.Support.AuxiliaryScale
import SpontaneousStochasticity.Goodexit.Scales

/-! # The common time in the one-viscosity exit estimate -/

public section

namespace SpontaneousStochasticity.Tight

open Algsuperdiff.Section5.Support
open Interfaces.Tight

/-- At the time used in §7.3, the viscous branch is bounded below and the
inviscid branch has the stated exact value. -/
theorem tight_fixed_viscosity_branches {cstar gamma b nu : ℝ} (hb : 0 < b)
    (hnu : 0 < nu) (hg : gamma < 1) (m n : ℤ)
    (hcap : nu ≤ (3 : ℝ) ^ (gamma * (n : ℝ))) :
    let L : ℝ := (3 : ℝ) ^ (m - n)
    let t := b * L / tightnessDiscount gamma n
    (3 : ℝ) ^ (2 * m : ℤ) / (nu * t) ≥ ((3 : ℝ) ^ (2 - gamma) / b) * L ∧
    (gamma / cstar) ^ (1 / 2 : ℝ) *
        ((3 : ℝ) ^ ((2 - gamma) * (m : ℝ)) / t) ^ (1 / (1 - gamma)) =
      (gamma / cstar) ^ (1 / 2 : ℝ) * ((3 : ℝ) ^ (2 - gamma) / b) ^
        (1 / (1 - gamma)) * L := by
  intro L t
  have hL : 0 < L := by dsimp [L]; positivity
  have hdiscount : 0 < tightnessDiscount gamma n := by unfold tightnessDiscount; positivity
  have ht : 0 < t := div_pos (mul_pos hb hL) hdiscount
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hgam : 1 - gamma ≠ 0 := by linarith only [hg]
  have hLpow : L = (3 : ℝ) ^ ((m : ℝ) - (n : ℝ)) := by
    dsimp only [L]
    rw [← Real.rpow_intCast, Int.cast_sub]
  constructor
  · have hscale : (3 : ℝ) ^ (gamma * (n : ℝ)) * t *
          (((3 : ℝ) ^ (2 - gamma) / b) * L) = (3 : ℝ) ^ (2 * m : ℤ) := by
      dsimp only [t]
      calc
        _ = (3 : ℝ) ^ (gamma * (n : ℝ)) * L * L * (3 : ℝ) ^ (2 - gamma) /
            tightnessDiscount gamma n := by field_simp
        _ = _ := by
          rw [hLpow, tightnessDiscount, ← Real.rpow_add h3, ← Real.rpow_add h3,
            ← Real.rpow_add h3, ← Real.rpow_sub h3, ← Real.rpow_intCast]
          congr 1
          push_cast
          ring
    calc
      ((3 : ℝ) ^ (2 - gamma) / b) * L =
          (3 : ℝ) ^ (2 * m : ℤ) / ((3 : ℝ) ^ (gamma * (n : ℝ)) * t) := by
        apply (eq_div_iff (by positivity)).2
        rw [mul_comm]
        exact hscale
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos hnu ht)
        (mul_le_mul_of_nonneg_right hcap ht.le)
  · have hscale : (3 : ℝ) ^ ((2 - gamma) * (m : ℝ)) / t =
        ((3 : ℝ) ^ (2 - gamma) / b) * (3 : ℝ) ^ ((1 - gamma) * ((m : ℝ) - n)) := by
      dsimp only [t]
      calc
        _ = ((3 : ℝ) ^ ((2 - gamma) * (m : ℝ)) * tightnessDiscount gamma n / L) / b := by
          field_simp
        _ = _ := by
          rw [hLpow, tightnessDiscount, ← Real.rpow_add h3, ← Real.rpow_sub h3, div_mul_eq_mul_div,
            ← Real.rpow_add h3]
          congr 2
          ring
    rw [hscale, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h3.le,
      show (1 - gamma) * ((m : ℝ) - n) * (1 / (1 - gamma)) = (m : ℝ) - n by
        field_simp [hgam], ← hLpow, mul_assoc]

/-- The factor in the time choice is fixed before the cube indices and the
positive viscosity. This makes the threshold test valid at the same time for
every viscosity below the cap in §7.3. -/
theorem tight_fixed_viscosity_choice {cstar gamma u0 : ℝ} (hcstar : 0 < cstar)
    (hg : 0 < gamma) (hg1 : gamma < 1) (hu0 : 0 < u0) :
    ∃ b : ℝ, b ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ (m n : ℤ) (nu : ℝ), 0 < nu →
      nu ≤ (3 : ℝ) ^ (gamma * (n : ℝ)) →
      let L : ℝ := (3 : ℝ) ^ (m - n)
      let t := b * L / tightnessDiscount gamma n
      u0 * L ≤ displacementMinScale nu cstar gamma t m := by
  let a := (3 : ℝ) ^ (2 - gamma)
  let G := (gamma / cstar) ^ (1 / 2 : ℝ)
  let u := (u0 / G) ^ (1 - gamma)
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  let b := min 1 (min (a / u0) (a / u))
  have hb : 0 < b := lt_min (by norm_num) (lt_min (div_pos ha hu0) (div_pos ha hu))
  refine ⟨b, ⟨hb, min_le_left _ _⟩, ?_⟩
  intro m n nu hnu hcap L t
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨hfirst, hsecond⟩ := tight_fixed_viscosity_branches (cstar := cstar)
    hb hnu hg1 m n hcap
  change a / b * L ≤ _ at hfirst
  change _ = G * (a / b) ^ (1 / (1 - gamma)) * L at hsecond
  have hbu0 : b ≤ a / u0 := (min_le_right _ _).trans (min_le_left _ _)
  have hbu : b ≤ a / u := (min_le_right _ _).trans (min_le_right _ _)
  have hcoef {v : ℝ} (hv : 0 < v) (hv' : b ≤ a / v) : v ≤ a / b := by
    exact (le_div_iff₀ hb).2 (by rw [mul_comm]; exact (le_div_iff₀ hv).mp hv')
  rw [Goodexit.exit_scale_eq, hsecond]
  refine le_min ((mul_le_mul_of_nonneg_right (hcoef hu0 hbu0) hL.le).trans hfirst) ?_
  apply mul_le_mul_of_nonneg_right _ hL.le
  have hpow := Real.rpow_le_rpow hu.le (hcoef hu hbu)
    (one_div_nonneg.mpr (sub_nonneg.mpr hg1.le))
  have hpower : u ^ (1 / (1 - gamma)) = u0 / G := by
    dsimp only [u]
    rw [← Real.rpow_mul (by positivity), show (1 - gamma) * (1 / (1 - gamma)) = 1 by
      field_simp [sub_ne_zero.mpr hg1.ne.symm], Real.rpow_one]
  rw [hpower] at hpow
  calc
    u0 = G * (u0 / G) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hG.le

end SpontaneousStochasticity.Tight
