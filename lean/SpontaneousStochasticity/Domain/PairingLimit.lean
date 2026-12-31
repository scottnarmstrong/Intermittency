module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The two limits in the localized rigidity argument -/

public section

namespace SpontaneousStochasticity.Domain

open Filter
open scoped Topology

/-- A fixed-scale local pairing estimate with vanishing viscous energy
forces the limiting pairing to vanish. First take the viscosity limit
at a fixed cell scale. Then take the limit of smaller cells, using
the strict exponent `1 - a > 0`. -/
theorem domain_pairing_zero_of_scale_estimate {a C B T D : ℝ} (ha : a < 1)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hD : 0 ≤ D)
    {r : ℕ → ℝ} (hr : ∀ m, 0 < r m) (hr₀ : Tendsto r atTop (𝓝 0))
    {P E g : ℕ → ℝ} {p : ℝ} (hP : Tendsto P atTop (𝓝 p))
    (hE : Tendsto E atTop (𝓝 0)) (hg : ∀ n, g n ≤ B)
    (h : ∀ m n, |P n| ≤ C * ((r m) ^ (-a / 2) * Real.sqrt (E n) +
      (r m) ^ (1 - a) * g n) * (T + r m * D)) :
    p = 0 := by
  have he : Tendsto (fun n => Real.sqrt (E n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hE)
  have hfixed (m : ℕ) : |p| ≤ C * ((r m) ^ (1 - a) * B) * (T + r m * D) := by
    have H (n : ℕ) :
        |P n| ≤ C * ((r m) ^ (-a / 2) * Real.sqrt (E n) +
          (r m) ^ (1 - a) * B) * (T + r m * D) :=
      (h m n).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left (hg n)
            (Real.rpow_nonneg (hr m).le _)) _) hC)
        (add_nonneg hT (mul_nonneg (hr m).le hD)))
    have ht := (((he.const_mul ((r m) ^ (-a / 2))).add_const
      ((r m) ^ (1 - a) * B)).const_mul C).mul_const (T + r m * D)
    simp only [mul_zero, zero_add] at ht
    exact le_of_tendsto_of_tendsto hP.abs ht (.of_forall H)
  have hpow : 0 < 1 - a := sub_pos.mpr ha
  have hsmall : Tendsto (fun m => (r m) ^ (1 - a)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hpow.ne'] using
      ((Real.continuousAt_rpow_const 0 (1 - a) (Or.inr hpow.le)).tendsto.comp hr₀)
  have hb : Tendsto (fun m => C * ((r m) ^ (1 - a) * B) * (T + r m * D)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      ((hsmall.mul_const B).const_mul C).mul ((hr₀.mul_const D).const_add T)
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto' hb hfixed) (abs_nonneg _))

end SpontaneousStochasticity.Domain
