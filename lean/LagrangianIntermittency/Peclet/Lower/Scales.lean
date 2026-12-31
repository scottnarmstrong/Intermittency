module

public import AnomalousScaling.Frozen.Defs.molecularRatio

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The molecular scale and the cell scale of Theorem 3.13 (`sections/05:21`, `05:59-67`)

`n_ν` is the largest `l` with `ϱ_l ≥ 1` (`lipec_molecularScale`, a floor of a logarithm), and the
`n` of Step 1 is the least integer with `ϱ_{n+2} ≤ 1/h` (`lipec_cellScale`, a ceiling). Their
characterizations are `lipec_one_le_molecularRatio_iff` and `lipec_molecularRatio_le_iff`, and the
scale facts of Step 1 are `(e.pe.scales)` (`lipec_pow_sub_lt`). -/

public section

open AnomalousScaling

namespace LagrangianIntermittency.Peclet

/-- `n_ν`, the largest integer `l` with `ϱ_l ≥ 1` (`sections/05:21`). -/
@[expose] noncomputable def lipec_molecularScale (ν γ cstar : ℝ) : ℤ :=
  ⌊Real.logb 3 (ν ^ 2 * γ / cstar) / (2 * γ)⌋

/-- The `n` of Step 1 (`sections/05:59`): the least integer with `ϱ_{n+2} ≤ 1/h`. -/
@[expose] noncomputable def lipec_cellScale (ν γ cstar h : ℝ) : ℤ :=
  ⌈Real.logb 3 (h * (ν ^ 2 * γ / cstar)) / (2 * γ)⌉ - 2

variable {ν γ cstar h : ℝ}

/-- `ϱ_l > 0`. -/
theorem lipec_molecularRatio_pos (hν : 0 < ν) (hγ : 0 < γ) (hc : 0 < cstar) (l : ℤ) :
    0 < molecularRatio ν γ cstar l := by
  unfold molecularRatio; positivity

/-- `ϱ_{l+k} = 3^{-2γk} ϱ_l` (`sections/05:21`). -/
theorem lipec_molecularRatio_add (ν γ cstar : ℝ) (l k : ℤ) :
    molecularRatio ν γ cstar (l + k) = (3 : ℝ) ^ (-(2 * γ * k)) * molecularRatio ν γ cstar l := by
  unfold molecularRatio
  rw [Int.cast_add, mul_add, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num)]
  field_simp

/-- `ϱ_l ≥ 1` exactly for `l ≤ n_ν`. -/
theorem lipec_one_le_molecularRatio_iff (hν : 0 < ν) (hγ : 0 < γ) (hc : 0 < cstar) (l : ℤ) :
    1 ≤ molecularRatio ν γ cstar l ↔ l ≤ lipec_molecularScale ν γ cstar := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * γ * (l : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [lipec_molecularScale, Int.le_floor, le_div_iff₀ (by positivity : 0 < 2 * γ),
    Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  unfold molecularRatio
  rw [one_le_div (by positivity), le_div_iff₀ hc, mul_comm cstar,
    show (l : ℝ) * (2 * γ) = 2 * γ * l by ring]

/-- `ϱ_l ≤ 1/h` exactly when `l` is at least the real number `log₃ (h ν² γ / c*) / (2γ)`. -/
theorem lipec_molecularRatio_le_iff (hν : 0 < ν) (hγ : 0 < γ) (hc : 0 < cstar) (hh : 0 < h) (l : ℤ) :
    molecularRatio ν γ cstar l ≤ 1 / h ↔
      Real.logb 3 (h * (ν ^ 2 * γ / cstar)) / (2 * γ) ≤ l := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * γ * (l : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_le_iff₀ (by positivity : 0 < 2 * γ),
    Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  unfold molecularRatio
  rw [div_le_div_iff₀ (by positivity) hh, mul_comm (l : ℝ), one_mul, ← mul_div_assoc,
    div_le_iff₀ hc]
  constructor <;> intro H <;> nlinarith

/-- `1 ≤ ϱ_{n_ν} < 3^{2γ}` (`sections/05:60`). -/
theorem lipec_molecularRatio_molecularScale (hν : 0 < ν) (hγ : 0 < γ) (hc : 0 < cstar) :
    1 ≤ molecularRatio ν γ cstar (lipec_molecularScale ν γ cstar) ∧
      molecularRatio ν γ cstar (lipec_molecularScale ν γ cstar) < (3 : ℝ) ^ (2 * γ) := by
  refine ⟨(lipec_one_le_molecularRatio_iff hν hγ hc _).2 le_rfl, ?_⟩
  have h1 : ¬ 1 ≤ molecularRatio ν γ cstar (lipec_molecularScale ν γ cstar + 1) := by
    rw [lipec_one_le_molecularRatio_iff hν hγ hc]; omega
  have h2 := lipec_molecularRatio_add ν γ cstar (lipec_molecularScale ν γ cstar) 1
  push_cast at h2
  rw [mul_one, Real.rpow_neg (by norm_num)] at h2
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * γ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [h2] at h1
  rw [not_le, inv_mul_lt_iff₀ h3, mul_one] at h1
  exact h1

/-- `ϱ_{n+2} ≤ 1/h < ϱ_{n+1}` for the cell scale `n` (`sections/05:59-60`). -/
theorem lipec_cellScale_spec (hν : 0 < ν) (hγ : 0 < γ) (hc : 0 < cstar) (hh : 0 < h) :
    molecularRatio ν γ cstar (lipec_cellScale ν γ cstar h + 2) ≤ 1 / h ∧
      1 / h < molecularRatio ν γ cstar (lipec_cellScale ν γ cstar h + 1) := by
  rw [lipec_molecularRatio_le_iff hν hγ hc hh, ← not_le, lipec_molecularRatio_le_iff hν hγ hc hh]
  unfold lipec_cellScale
  refine ⟨by push_cast; simpa using Int.le_ceil _, ?_⟩
  push_cast
  have := Int.ceil_lt_add_one (Real.logb 3 (h * (ν ^ 2 * γ / cstar)) / (2 * γ))
  have := Int.le_ceil (Real.logb 3 (h * (ν ^ 2 * γ / cstar)) / (2 * γ))
  push Not
  linarith

/-- `n_ν < n` once `h ≥ 3` and `γ ≤ 1/256` (`sections/05:60-61`). -/
theorem lipec_molecularScale_lt_cellScale (hν : 0 < ν) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 256) (hc : 0 < cstar)
    (hh : 3 ≤ h) : lipec_molecularScale ν γ cstar < lipec_cellScale ν γ cstar h := by
  have hh0 : 0 < h := by linarith
  obtain ⟨h1, -⟩ := lipec_molecularRatio_molecularScale hν hγ hc
  have h2 := lipec_molecularRatio_add ν γ cstar (lipec_molecularScale ν γ cstar) 2
  push_cast at h2
  have h4 : (3 : ℝ) ^ (-(2 * γ * 2)) * 1 ≤ molecularRatio ν γ cstar (lipec_molecularScale ν γ cstar + 2) := by
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : 1 / h < (3 : ℝ) ^ (-(2 * γ * 2)) := by
    calc 1 / h ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hh
      _ = (3 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; simp
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h6 : ¬ Real.logb 3 (h * (ν ^ 2 * γ / cstar)) / (2 * γ) ≤ ((lipec_molecularScale ν γ cstar + 2 : ℤ) : ℝ) :=
    fun H ↦ by
      have := (lipec_molecularRatio_le_iff hν hγ hc hh0 _).2 H
      linarith
  rw [not_le] at h6
  unfold lipec_cellScale
  have := Int.lt_ceil.2 h6
  omega

/-- `3^{2γ(n - n_ν)} < h` (`sections/05:61`, before `(e.pe.scales)`). -/
theorem lipec_rpow_sub_lt (hν : 0 < ν) (hγ : 0 < γ) (hc : 0 < cstar) (hh : 0 < h) :
    (3 : ℝ) ^ (2 * γ * ((lipec_cellScale ν γ cstar h : ℝ) - lipec_molecularScale ν γ cstar)) < h := by
  set a := lipec_molecularScale ν γ cstar
  set n := lipec_cellScale ν γ cstar h
  obtain ⟨-, h1⟩ := lipec_molecularRatio_molecularScale hν hγ hc
  obtain ⟨-, h2⟩ := lipec_cellScale_spec hν hγ hc hh
  have h3 := lipec_molecularRatio_add ν γ cstar a (n + 1 - a)
  rw [show a + (n + 1 - a) = n + 1 by ring] at h3
  have h4 : (0 : ℝ) < (3 : ℝ) ^ (2 * γ * ((n : ℝ) - a)) := Real.rpow_pos_of_pos (by norm_num) _
  have h5 : molecularRatio ν γ cstar (n + 1) <
      ((3 : ℝ) ^ (2 * γ * ((n : ℝ) - a)))⁻¹ := by
    rw [h3, ← Real.rpow_neg (by norm_num)]
    calc _ < (3 : ℝ) ^ (-(2 * γ * ((n + 1 - a : ℤ) : ℝ))) * (3 : ℝ) ^ (2 * γ) :=
          mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos (by norm_num) _)
      _ = _ := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  have := h2.trans h5
  rwa [one_div, inv_lt_inv₀ hh h4] at this

/-- `(e.pe.scales)` (`sections/05:61-63`): `3^{n - n_ν} < h^{1/(2γ)}`. -/
theorem lipec_zpow_sub_lt (hν : 0 < ν) (hγ : 0 < γ) (hc : 0 < cstar) (hh : 0 < h) :
    (3 : ℝ) ^ (lipec_cellScale ν γ cstar h - lipec_molecularScale ν γ cstar) <
      h ^ (1 / (2 * γ)) := by
  have h1 := lipec_rpow_sub_lt hν hγ hc hh
  have h2 := Real.rpow_lt_rpow (by positivity) h1 (by positivity : 0 < 1 / (2 * γ))
  rwa [← Real.rpow_mul (by norm_num), show 2 * γ * ((lipec_cellScale ν γ cstar h : ℝ) -
      lipec_molecularScale ν γ cstar) * (1 / (2 * γ)) =
      ((lipec_cellScale ν γ cstar h - lipec_molecularScale ν γ cstar : ℤ) : ℝ) by
        push_cast; field_simp, Real.rpow_intCast] at h2

end LagrangianIntermittency.Peclet
