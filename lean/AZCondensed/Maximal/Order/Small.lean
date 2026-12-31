module

public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Maximal.Basic.OrderRange
import AZCondensed.Slopes.Real.CovarianceAbsorption
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! Parameter and auxiliary moment bounds in Section 5. -/

public section

open Filter Set
open scoped Topology

namespace AZCondensed.Maximal

/-- Equation (6.2). The decay and uniform smallness in the stated range of orders. The auxiliary
moment bound is a projection of the common localized-regularity witness. -/
theorem order_small_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ min γ₀ (1 / 4) →
    ∀ p : ℝ, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      (3 : ℝ) ^ (-blockLength γ) ≤ Real.sqrt γ ∧
      (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * γ) ≤ ε := by
  have ht := AZCondensed.Slopes.covariance_prefactor_le_and_tendsto_zero.2
  have hevent : ∀ᶠ γ : ℝ in 𝓝[>] 0,
      (blockLength γ : ℝ) ^ (21 / 5 : ℝ) * γ ^ (1 / 10 : ℝ) < ε :=
    ht (Iio_mem_nhds hε)
  obtain ⟨γ₀, hγ₀, hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hevent
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ hγbound p hp hp'
  have hγmax : γ ≤ 1 / 4 := hγbound.trans (min_le_right _ _)
  have hγone : γ ≤ 1 := hγmax.trans (by norm_num)
  have hlog : Real.logb 3 γ < 0 := Real.logb_neg (by norm_num) hγ (by linarith)
  have hceil : (3 / 4 : ℝ) * |Real.logb 3 γ| ≤ (blockLength γ : ℝ) := Int.le_ceil _
  have hhpos : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num) (abs_pos.2 hlog.ne))
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ by omega)
  constructor
  · calc
      (3 : ℝ) ^ (-blockLength γ) = (3 : ℝ) ^ (-(blockLength γ : ℝ)) := by
        rw [← Real.rpow_intCast, Int.cast_neg]
      _ ≤ (3 : ℝ) ^ (Real.logb 3 γ * (1 / 2 : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [abs_of_neg hlog] at hceil
        linarith only [hceil, hlog]
      _ = Real.sqrt γ := by
        rw [Real.rpow_mul (by norm_num : 0 ≤ (3 : ℝ)),
          Real.rpow_logb (by norm_num) (by norm_num) hγ, Real.sqrt_eq_rpow]
  · have hsqrt : Real.sqrt (p * γ) ≤ γ ^ (1 / 10 : ℝ) := by
      calc
        _ ≤ (γ / (blockLength γ : ℝ)) ^ (1 / 4 : ℝ) :=
          (order_range_bounds hγ hγmax hp hp').2
        _ ≤ γ ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity)
          (div_le_self hγ.le hh) (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hγ hγone (by norm_num)
    have hpow : (blockLength γ : ℝ) ^ 4 ≤ (blockLength γ : ℝ) ^ (21 / 5 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
    exact (mul_le_mul hpow hsqrt (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)).trans
      (hsmall ⟨hγ, hγbound.trans (min_le_left _ _)⟩).le

end AZCondensed.Maximal
