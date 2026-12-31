module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Model.Core.Cubes
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The lattice and moment range used in the above-root expansion -/

public section

open Homogenization
open scoped Pointwise

namespace AnomalousScaling.Root

/-- A point on the root-scale lattice lies on the finer lattice for part (a). -/
theorem root_grid_at_root {d : ℕ} (c : ℤ) (x : Vec d)
    (hx : ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ c • fun i ↦ (z i : ℝ)) :
    ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (c - 2) • fun i ↦ (z i : ℝ) := by
  obtain ⟨z, rfl⟩ := hx
  refine ⟨(9 : ℤ) • z, ?_⟩
  have he : (3 : ℝ) ^ c = (3 : ℝ) ^ (c - 2) * 9 := by
    conv_lhs => rw [show c = (c - 2) + 2 by omega, zpow_add₀ three_ne_zero]
    norm_num
  rw [he]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  ring

/-- The factor `pγ` in the base profile is at most one throughout the range. -/
theorem root_range_p_mul_gamma_le_of_one_le {κ c γ₀ γ p : ℝ} {h : ℕ}
    (hr : (γ, p) ∈ pressureRange κ c γ₀) (hc : c ≤ 1) (hγ : γ ≤ 1)
    (hh : (h : ℤ) = blockLength κ γ) (hh₁ : (1 : ℝ) ≤ h) :
    p * γ ≤ 1 := by
  have hp := hr.2.2.1
  have hγ0 := hr.1
  have hh0 : 0 < (h : ℝ) := zero_lt_one.trans_le hh₁
  have hp' : p ≤ c * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have hh' : (h : ℝ) = (blockLength κ γ : ℤ) := by exact_mod_cast hh
    rw [hh']
    exact hr.2.2.2
  rw [Real.rpow_neg (by positivity : 0 ≤ γ * (h : ℝ)), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.2 (by positivity : 0 < γ * (h : ℝ)))] at hp'
  have hg : γ ≤ Real.sqrt (γ * h) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), pow_two]
    exact mul_le_mul_of_nonneg_left (hγ.trans hh₁) hr.1.le
  exact (mul_le_mul_of_nonneg_left hg (by linarith only [hp])).trans (hp'.trans hc)

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem root_range_p_mul_gamma_le {κ c γ₀ γ p : ℝ} {h : ℕ}
    (hr : (γ, p) ∈ admissibleRange κ c γ₀) (hc : c ≤ 1) (hγ : γ ≤ 1)
    (hh : (h : ℤ) = blockLength κ γ) (hh₁ : (1 : ℝ) ≤ h) :
    p * γ ≤ 1 := by
  exact root_range_p_mul_gamma_le_of_one_le (admissibleRange_subset_pressureRange κ c γ₀ hr) hc hγ hh hh₁

end AnomalousScaling.Root
