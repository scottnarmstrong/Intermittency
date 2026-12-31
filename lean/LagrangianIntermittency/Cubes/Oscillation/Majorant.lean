module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IntermittentField.Dissipation.Moments.Osc.Weights

/-! # The majorant of the backward chain (Proposition 4.3, (e.cubes.chain))

The right side of *The intermittent field*'s `(4.13)` is bounded by a sum of the three factors
`exp(-α(i-j)) · D · A_i · F_i`: a geometric weight, a constant, the exponential of the excess of the
count of bad scales, and the mean gradient (the terminal term being a constant). -/

public section

open Finset

namespace LagrangianIntermittency

open IntermittentField

theorem liosc_majorant {Hb : ℕ} (hHb : 0 < Hb) {Kb δ : ℝ} (hKb : 1 ≤ Kb)
    (hδ : 4 * Real.log (4 * Kb) * δ ≤ Real.log 2 / Hb) (j J : ℤ) (hjJ : j ≤ J) (Nc : ℤ → ℕ)
    {g : ℤ → ℝ} (hg : ∀ i, 0 ≤ g i) {Top : ℝ} (hTop : 0 ≤ Top) :
    ∑ i ∈ Icc j J, (4 : ℝ) ^ (-((i - j : ℤ) : ℝ) / Hb) * (4 * Kb) ^ (4 * Nc i) * g i +
        Top * ((4 : ℝ) ^ (-((J + 1 - j : ℤ) : ℝ) / Hb) * (4 * Kb) ^ (4 * Nc J)) ≤
      ∑ i ∈ Icc j (J + 1), (Real.exp (-(Real.log 2 / Hb) * ((i - j : ℤ) : ℝ)) *
          Real.exp (Real.log 2 / Hb * (Hb + 1))) *
        (Real.exp (4 * Real.log (4 * Kb) * max 0
            ((Nc (min i J) : ℝ) - δ * (((min i J : ℤ) : ℝ) - j + Hb + 1))) *
            if i ≤ J then g i else Top) := by
  have hH : (0 : ℝ) < Hb := by exact_mod_cast hHb
  have hw (i : ℤ) (hi : i ∈ Icc j (J + 1)) :
      (4 : ℝ) ^ (-((i - j : ℤ) : ℝ) / Hb) * (4 * Kb) ^ (4 * Nc (min i J)) ≤
        Real.exp (-(Real.log 2 / Hb) * ((i - j : ℤ) : ℝ)) *
          (Real.exp (Real.log 2 / Hb * (Hb + 1)) *
            Real.exp (4 * Real.log (4 * Kb) * max 0
              ((Nc (min i J) : ℝ) - δ * (((min i J : ℤ) : ℝ) - j + Hb + 1)))) := by
    have hi' := (mem_Icc.mp hi)
    have hv : 0 ≤ ((min i J : ℤ) : ℝ) - j + Hb + 1 := by
      have : (j : ℝ) ≤ ((min i J : ℤ) : ℝ) := by exact_mod_cast le_min hi'.1 hjJ
      linarith
    have hv' : ((min i J : ℤ) : ℝ) - j + Hb + 1 ≤ ((i - j : ℤ) : ℝ) + Hb + 1 := by
      have : ((min i J : ℤ) : ℝ) ≤ i := by exact_mod_cast min_le_left i J
      rw [Int.cast_sub]
      linarith
    exact osc_weight_le hH (by linarith) (Real.log_nonneg (by linarith)) hδ hv hv' _
  have hsplit : Icc j (J + 1) = insert (J + 1) (Icc j J) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [hsplit, sum_insert (by simp), add_comm]
  refine add_le_add ?_ (sum_le_sum fun i hi ↦ ?_)
  · have hJs : J + 1 ∈ Icc j (J + 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have := mul_le_mul_of_nonneg_left (hw (J + 1) hJs) hTop
    simp only [min_eq_right (by omega : J ≤ J + 1), ite_eq_right (show ¬J + 1 ≤ J by omega)]
    simp only [min_eq_right (by omega : J ≤ J + 1)] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  · have hiJ : i ≤ J := (mem_Icc.mp hi).2
    have his : i ∈ Icc j (J + 1) := mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by omega⟩
    have := mul_le_mul_of_nonneg_right (hw i his) (hg i)
    simp only [min_eq_left hiJ, ite_eq_left hiJ] at this ⊢
    calc _ ≤ _ := this
      _ = _ := by ring

end LagrangianIntermittency
