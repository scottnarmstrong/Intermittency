module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn

import AnomalousScaling.Frozen.fixed_p_growth
import AnomalousScaling.Frozen.inner_smallest_scale
import IntermittentField.Frozen.structureFn_eq_structureFunction
import LagrangianIntermittency.Similarity.ESS.Cells

/-! # The lower bound for the cell structure function (`sections/05:69-71`, `05-peclet.tex:116-118`)

AZ's Theorem 1.3 (for the given `C_mol`) and Proposition 3.8(c) give, for every
unit vector `e'`, `log 𝒮_p(m;n) ≥ (log 3) A_d(p) γ (m-n-2)(1 - C₁/h) - 2 C₁ p √γ`. -/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency.Peclet

variable {d : ℕ}

/-- For `γ ≤ 1/256` and `κ > 2/3`, the block length is at least `4`. -/
theorem lipec_four_le_blockLength {κ γ : ℝ} (hκ : 2 / 3 < κ) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 256) :
    (4 : ℝ) ≤ blockLength κ γ := by
  have h1 : Real.logb 3 γ < -5 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hγ]
    calc γ ≤ 1 / 256 := hγ1
      _ < (3 : ℝ) ^ (-5 : ℝ) := by
        rw [Real.rpow_neg (by norm_num)]
        norm_num
  have h2 : 5 < |Real.logb 3 γ| := by linarith [neg_le_abs (Real.logb 3 γ)]
  have h3 : (3 : ℝ) < κ * |Real.logb 3 γ| := by nlinarith
  have := Int.lt_ceil.2 h3
  have h4 : (3 : ℤ) < blockLength κ γ := by simpa [blockLength] using this
  exact_mod_cast (by omega : (4 : ℤ) ≤ blockLength κ γ)

/-- The block length is large for small `γ`. -/
theorem lipec_le_blockLength {κ : ℝ} (hκ : 2 / 3 < κ) (H : ℝ) :
    ∃ γ₂ : ℝ, 0 < γ₂ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₂ → H ≤ blockLength κ γ := by
  refine ⟨(3 : ℝ) ^ (-(3 / 2 * |H|)), by positivity, fun γ hγ hle ↦ ?_⟩
  have h1 : Real.logb 3 γ ≤ -(3 / 2 * |H|) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hγ]; exact hle
  have h2 : 3 / 2 * |H| ≤ |Real.logb 3 γ| := by linarith [neg_le_abs (Real.logb 3 γ)]
  have h3 : |H| ≤ κ * |Real.logb 3 γ| := by nlinarith [abs_nonneg H, abs_nonneg (Real.logb 3 γ)]
  exact (le_abs_self H).trans (h3.trans (Int.le_ceil _))

/-- The lower bound for the cell structure function at molecular constant `C_mol`. -/
theorem lipec_structureFn_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (Cmol : ℝ)
    (hCmol : 0 ≤ Cmol) :
    ∃ c C₁ γ₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C₁ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (m : ℤ) (hl : n + 2 ≤ m),
      ENNReal.ofReal (Real.exp (Real.log 3 * growthExponent d p * γ * (m - (n + 2)) *
          (1 - C₁ / blockLength κ γ) - 2 * C₁ * p * Real.sqrt γ)) ≤ structureFn M e' p m n hl := by
  obtain ⟨c, hc0, hc1, H⟩ := fixed_p_growth d hd cstar hcstar κ hκ
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀1, Hm⟩ := H Cmol hCmol
  obtain ⟨-, γ₁, C₂, hγ₁, hγ₁1, hC₂, hin⟩ := inner_smallest_scale d hd cstar hcstar
  refine ⟨c, max C C₂, min γ₀ γ₁, hc0, hc1, hC.trans (le_max_left _ _), lt_min hγ₀ hγ₁,
    (min_le_left _ _).trans hγ₀1, ?_⟩
  intro γ hγ hγle p hp hpc M hM hrot n hmol e' he' m hl
  have hγ0 : γ ≤ γ₀ := hγle.trans (min_le_left _ _)
  have hγ1 : γ ≤ γ₁ := hγle.trans (min_le_right _ _)
  have hh4 : (4 : ℝ) ≤ blockLength κ γ := lipec_four_le_blockLength hκ.1 hγ (hγ0.trans hγ₀1)
  have hhpos : (0 : ℝ) < blockLength κ γ := by linarith
  have hpγ : p ≤ γ ^ (-(1 / 2 : ℝ)) := ESS.le_rpow_of_le_mul_rpow hc1 hγ (by linarith) hpc
  have hbr : ∀ m' (hl' : n + 2 ≤ m'), structureFn M e' p m' n hl' = structureFunction M n e' e' p m' :=
    fun m' hl' ↦ structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγ0.trans hγ₀1⟩ M hM hrot n e'
      e' he' he' p hp m' hl'
  obtain ⟨hpos, hfin, hlog⟩ := Hm γ hγ hγ0 p hp hpc M hM hrot n hmol e' e' he'
    (fun h0 ↦ by simp [Book.Ch02.vecNorm, h0] at he') m hl
  obtain ⟨hpos2, hfin2, -⟩ := Hm γ hγ hγ0 p hp hpc M hM hrot n hmol e' e' he'
    (fun h0 ↦ by simp [Book.Ch02.vecNorm, h0] at he') (n + 2) le_rfl
  have hL := (((hin γ hγ hγ1 M hM hrot).2 n e' e' he' he').2 p hp hpγ).2.2
  rw [← hbr (n + 2) le_rfl] at hpos2 hfin2 hL hlog
  rw [← hbr m hl] at hpos hfin hlog
  have hS := ENNReal.toReal_pos hpos.ne' hfin.ne
  set S := (structureFn M e' p m n hl).toReal with hSdef
  have hS2 := ENNReal.toReal_pos hpos2.ne' hfin2.ne
  rw [Real.log_div hS.ne' hS2.ne'] at hlog
  rw [abs_le] at hlog hL
  have hA : 0 ≤ growthExponent d p := by
    have := ESS.half_le_growthExponent (d := d) hp; linarith
  have hk : (0 : ℝ) ≤ (m : ℝ) - (n + 2) := by
    have : ((n + 2 : ℤ) : ℝ) ≤ m := by exact_mod_cast hl
    push_cast at this; linarith
  have hQ : 0 ≤ growthExponent d p * γ * ((m : ℝ) - (n + 2)) := by positivity
  have hps : 0 ≤ p * Real.sqrt γ := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  set h := (blockLength κ γ : ℝ)
  set Q := growthExponent d p * γ * ((m : ℝ) - (n + 2))
  have hCh : 0 ≤ max C C₂ / h := by positivity
  have e1 : Real.log 3 * growthExponent d p * γ * (↑m - (↑n + 2)) = Real.log 3 * Q := by ring
  have hCQ : C / h * growthExponent d p * γ * ((m : ℝ) - (n + 2)) ≤ max C C₂ / h * Q := by
    have : C / h * growthExponent d p * γ * ((m : ℝ) - (n + 2)) = C / h * Q := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by gcongr; exact le_max_left _ _) hQ
  have hC1 : C * p * Real.sqrt γ ≤ max C C₂ * (p * Real.sqrt γ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hps
  have hC2 : C₂ * p * Real.sqrt γ ≤ max C C₂ * (p * Real.sqrt γ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hps
  have hT : Real.log 3 * Q * (1 - max C C₂ / h) - 2 * max C C₂ * p * Real.sqrt γ ≤
      Real.log S := by
    rw [e1] at hlog
    nlinarith [mul_nonneg hCh hQ, mul_le_mul_of_nonneg_left hl3 (mul_nonneg hCh hQ)]
  rw [e1]
  calc _ ≤ ENNReal.ofReal (Real.exp (Real.log S)) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hT)
    _ = _ := by rw [Real.exp_log hS, ENNReal.ofReal_toReal hfin.ne]

end LagrangianIntermittency.Peclet
