module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.profile
public import LagrangianIntermittency.Frozen.Defs.pecletNumber
public import LagrangianIntermittency.Peclet.Lower.Scales

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The Péclet number against the scales (`sections/05:63-67`)

Step 1 of the proof of Theorem 3.13: `Pe_m` is comparable to `(1 + ϱ_m⁻¹)^{1/2}` (the profile `S_m`
of Definition 2.1 within a factor `2`), and for the cell scale `n` of `lipec_cellScale` this gives
`(e.pe.peclet)`: `(2/3) √h 3^{γ(m-n-2)} ≤ Pe_m ≤ 3 √h 3^{γ(m-n-2)}` for `Pe_m ≥ 4`. -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency.Peclet

variable {d : ℕ}

/-- The profile `S_m = ν (1 + ϱ_m⁻¹)^{1/2}` (`sections/05:63`). -/
theorem lipec_profile_eq {ν γ cstar : ℝ} (hν : 0 < ν) (hγ : 0 < γ) (hc : 0 < cstar) (m : ℤ) :
    profile ν γ cstar m = ν * Real.sqrt (1 + (molecularRatio ν γ cstar m)⁻¹) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * γ * (m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  unfold profile molecularRatio
  rw [← Real.sqrt_sq hν.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hν.le]
  congr 2
  field_simp

/-- If `|σ̄_m - S_m| ≤ σ̄_m/2` then `(2/3) (1 + ϱ_m⁻¹)^{1/2} ≤ Pe_m ≤ 2 (1 + ϱ_m⁻¹)^{1/2}`. -/
theorem lipec_peclet_sqrt {M : ABKModel d} {γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) {m : ℤ}
    (hσ : |sigmaBar M m - profile M.nu γ cstar m| ≤ sigmaBar M m / 2) :
    2 / 3 * Real.sqrt (1 + (molecularRatio M.nu γ cstar m)⁻¹) ≤ pecletNumber M m ∧
      pecletNumber M m ≤ 2 * Real.sqrt (1 + (molecularRatio M.nu γ cstar m)⁻¹) := by
  have hν := M.nu_pos
  rw [abs_le] at hσ
  rw [lipec_profile_eq hν hγ hc] at hσ
  unfold pecletNumber
  set s := Real.sqrt (1 + (molecularRatio M.nu γ cstar m)⁻¹)
  constructor
  · rw [le_div_iff₀ hν]; nlinarith [hσ.1, hσ.2]
  · rw [div_le_iff₀ hν]; nlinarith [hσ.1, hσ.2]

/-- `(e.pe.peclet)` and `ϱ_m ≤ 1/3`, `2γ(m - n_ν) ≥ 1` for `Pe_m ≥ 4` (`sections/05:63-67`). -/
theorem lipec_peclet_bounds (M : ABKModel d) {γ cstar h : ℝ} (m : ℤ) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 256)
    (hc : 0 < cstar) (hh : 3 ≤ h)
    (hσ : |sigmaBar M m - profile M.nu γ cstar m| ≤ sigmaBar M m / 2) (hPe : 4 ≤ pecletNumber M m) :
    molecularRatio M.nu γ cstar m ≤ 1 / 3 ∧
      1 ≤ 2 * γ * ((m : ℝ) - lipec_molecularScale M.nu γ cstar) ∧
      2 / 3 * Real.sqrt h * (3 : ℝ) ^ (γ * ((m : ℝ) - lipec_cellScale M.nu γ cstar h - 2)) ≤
        pecletNumber M m ∧
      pecletNumber M m ≤
        3 * Real.sqrt h * (3 : ℝ) ^ (γ * ((m : ℝ) - lipec_cellScale M.nu γ cstar h - 2)) := by
  have hν := M.nu_pos
  have hh0 : 0 < h := by linarith
  set n := lipec_cellScale M.nu γ cstar h
  set a := lipec_molecularScale M.nu γ cstar
  obtain ⟨hlo, hup⟩ := lipec_peclet_sqrt (M := M) hγ hc hσ
  have hrho := lipec_molecularRatio_pos hν hγ hc m
  set ρ := molecularRatio M.nu γ cstar m with hρ
  have hρ3' : 3 ≤ ρ⁻¹ := by
    have h2 : (2 : ℝ) ≤ Real.sqrt (1 + ρ⁻¹) := by linarith
    have h4 := Real.sq_sqrt (show 0 ≤ 1 + ρ⁻¹ by positivity)
    nlinarith
  have hρ3 : ρ ≤ 1 / 3 := by
    calc ρ = ρ⁻¹⁻¹ := (inv_inv ρ).symm
      _ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hρ3'
      _ = 1 / 3 := by norm_num
  refine ⟨hρ3, ?_, ?_⟩
  · obtain ⟨h1, -⟩ := lipec_molecularRatio_molecularScale hν hγ hc
    have h2 := lipec_molecularRatio_add M.nu γ cstar a (m - a)
    rw [show a + (m - a) = m by ring] at h2
    by_contra H
    rw [not_le] at H
    have h3 : (3 : ℝ) ^ (-1 : ℝ) < (3 : ℝ) ^ (-(2 * γ * ((m - a : ℤ) : ℝ))) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_neg_one] at h3
    have : (3 : ℝ) ^ (-(2 * γ * ((m - a : ℤ) : ℝ))) ≤ ρ := by
      rw [hρ, h2]; exact le_mul_of_one_le_right (by positivity) h1
    linarith
  have hE : (0 : ℝ) < (3 : ℝ) ^ (γ * ((m : ℝ) - n - 2)) := Real.rpow_pos_of_pos (by norm_num) _
  set E := (3 : ℝ) ^ (γ * ((m : ℝ) - n - 2)) with hEdef
  have hsh := lipec_molecularRatio_add M.nu γ cstar (n + 2) (m - (n + 2))
  rw [show n + 2 + (m - (n + 2)) = m by ring] at hsh
  obtain ⟨hs1, hs2⟩ := lipec_cellScale_spec hν hγ hc hh0
  have hs3 := lipec_molecularRatio_add M.nu γ cstar (n + 1) 1
  rw [show n + 1 + 1 = n + 2 by ring] at hs3
  push_cast at hs3
  set r2 := molecularRatio M.nu γ cstar (n + 2)
  have hr2 : 0 < r2 := lipec_molecularRatio_pos hν hγ hc _
  have hr1 : h ≤ r2⁻¹ := by
    rw [le_inv_comm₀ hh0 hr2]; simpa [one_div] using hs1
  have hr3 : (3 : ℝ) ^ (2 * γ) ≤ 1 + 4 * γ := by
    have := rpow_one_add_le_one_add_mul_self (s := 2) (by norm_num) (p := 2 * γ) (by positivity)
      (by linarith)
    norm_num at this
    linarith
  have hr4 : r2⁻¹ ≤ (1 + 4 * γ) * h := by
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * γ) := Real.rpow_pos_of_pos (by norm_num) _
    have h4 : ((3 : ℝ) ^ (2 * γ))⁻¹ / h < r2 := by
      have e : r2 = ((3 : ℝ) ^ (2 * γ))⁻¹ * molecularRatio M.nu γ cstar (n + 1) := by
        rw [hs3, mul_one, Real.rpow_neg (by norm_num)]
      rw [e, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_left (by simpa [one_div] using hs2) (by positivity)
    have h5 := inv_strictAnti₀ (by positivity) h4
    rw [inv_div, div_inv_eq_mul] at h5
    calc r2⁻¹ ≤ _ := h5.le
      _ ≤ _ := by nlinarith
  have hρE : ρ⁻¹ = E ^ 2 * r2⁻¹ := by
    have h1 : E ^ 2 = (3 : ℝ) ^ (2 * γ * ((m - (n + 2) : ℤ) : ℝ)) := by
      rw [hEdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [← hρ] at hsh
    rw [hsh, mul_inv, ← Real.rpow_neg (by norm_num), neg_neg, h1]
  have hsq : Real.sqrt (E ^ 2 * r2⁻¹) = E * Real.sqrt r2⁻¹ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hE.le]
  constructor
  · have : E * Real.sqrt h ≤ Real.sqrt (1 + ρ⁻¹) := by
      calc E * Real.sqrt h ≤ E * Real.sqrt r2⁻¹ := by gcongr
        _ = Real.sqrt (ρ⁻¹) := by rw [hρE, hsq]
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    nlinarith
  · refine hup.trans ?_
    have h1 : ρ⁻¹ ≤ E ^ 2 * ((1 + 4 * γ) * h) := by
      rw [hρE]; exact mul_le_mul_of_nonneg_left hr4 (by positivity)
    have h2 : Real.sqrt (1 + ρ⁻¹) ≤ 3 / 2 * Real.sqrt h * E := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt hh0.le]
      nlinarith [mul_nonneg (sq_nonneg E) hh0.le, mul_nonneg (mul_nonneg (sq_nonneg E) hh0.le) hγ.le]
    linarith

end LagrangianIntermittency.Peclet
