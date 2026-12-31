module

public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.blockLength
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import AZCondensed.Growth.Basic.IncrementScales
import Mathlib.Tactic.Positivity

/-! # Molecular condition on the increment grid -/

public section

namespace AZCondensed.Misc

/-- Theorem 9.3 (molecular). The molecular ratio at the grid scale is bounded by the
separation-based hypothesis. -/
theorem molecularRatio_le_of_increment (cstar lam γ ν : ℝ) (hcstar : 0 < cstar)
    (hlam : 0 ≤ lam) (hγ : 0 < γ) (m : ℤ) (r : ℝ) (hr : 0 < r)
    (hrm : r ≤ (3 : ℝ) ^ (m - 5))
    (hν : ν ^ 2 * γ ≤ lam / blockLength γ * cstar * r ^ (2 * γ)) :
    let n : ℤ := ⌈Real.logb 3 r⌉ + 1
    molecularRatio ν γ cstar (n + 2) ≤
      lam / blockLength γ * (r / (3 : ℝ) ^ (n + 2)) ^ (2 * γ) ∧
    lam / blockLength γ * (r / (3 : ℝ) ^ (n + 2)) ^ (2 * γ) ≤
      lam / blockLength γ := by
  intro n
  have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hs : 0 < (3 : ℝ) ^ (n + 2) := zpow_pos (by norm_num) _
  have hsep : 27 ≤ (3 : ℝ) ^ (n + 2) / r :=
    (AZCondensed.Growth.increment_scales m r hr hrm).2.2.1
  have hrle : r ≤ (3 : ℝ) ^ (n + 2) := by
    have := (le_div_iff₀ hr).mp hsep
    linarith
  constructor
  · unfold molecularRatio
    have hpow : (3 : ℝ) ^ (2 * γ * ↑(n + 2)) = ((3 : ℝ) ^ (n + 2)) ^ (2 * γ) := by
      rw [mul_comm (2 * γ), Real.rpow_mul (by norm_num), Real.rpow_intCast]
    rw [hpow, Real.div_rpow hr.le hs.le, ← mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos hcstar (Real.rpow_pos_of_pos hs _))
      (Real.rpow_pos_of_pos hs _)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hν (Real.rpow_nonneg hs.le (2 * γ))]
  · have hfac : (r / (3 : ℝ) ^ (n + 2)) ^ (2 * γ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hr.le hs.le) ((div_le_one hs).mpr hrle) (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac
      (div_nonneg hlam (by exact_mod_cast hh) : 0 ≤ lam / (blockLength γ : ℝ))

end AZCondensed.Misc
