module
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn

import AnomalousScaling.Exports.AlmostMonotone
import IntermittentField.Frozen.structureFn_eq_structureFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Proof of `IntermittentField.structureFn_almost_monotone`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

/-- Proposition 4.1(1): positivity, finiteness and almost monotonicity of `𝒮_p(·;n)`. -/
theorem structureFn_almost_monotone (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hstar : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      (∀ (s : ℤ) (hs : n + 2 ≤ s), 0 < structureFn M e' p s n hs ∧ structureFn M e' p s n hs < ⊤) ∧
      (∀ (s s' : ℤ) (hs' : n + 2 ≤ s') (hss' : s' ≤ s),
        blockLength κ γ ∣ s - s' ∨ s' = n + 2 →
        structureFn M e' p s' n hs' ≤
          ENNReal.ofReal (Real.exp (C * p * Real.sqrt γ)) * structureFn M e' p s n (hs'.trans hss')) ∧
      Real.exp (C * p * Real.sqrt γ) < 2 := by
  obtain ⟨c, C, C', γ₀, hc, hc₁, hC, hC', hγ₀, hγ₀max, hmono⟩ :=
    Exports.structureFunction_almostMonotone_of_le_blockLength d hd cstar hcstar κ hκ
  let Hstar := max C' (4 * C ^ 2)
  have hHstar : 1 ≤ Hstar := hC'.trans (le_max_left _ _)
  refine ⟨c, γ₀, C, Hstar, hc, hc₁, hγ₀, hγ₀max, hC, hHstar, ?_⟩
  intro R hR γ hγ hγle hblock M hM hrot n hρ p hp hpmax e' he'
  have honeR : 1 ≤ 1 + R := by linarith only [hR]
  have hheight : Hstar ≤ (blockLength κ γ : ℝ) :=
    (le_mul_of_one_le_right (zero_le_one.trans hHstar) honeR).trans hblock
  have hC'block : C' * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ blockLength κ γ :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hρ 1) (zero_le_one.trans hC')).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hblock)
  have hbridge (s : ℤ) (hs : n + 2 ≤ s) :=
    structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγle.trans hγ₀max⟩
      M hM hrot n e' e' he' he' p hp s hs
  obtain ⟨hpos, hcompare⟩ :=
    hmono γ hγ hγle p hp hpmax M hM hrot n hC'block e' e' he' he'
  refine ⟨fun s hs ↦ ?_, fun s s' hs' hss' hres ↦ ?_, ?_⟩
  · rw [hbridge s hs]
    exact hpos s hs
  · rw [hbridge s' hs', hbridge s (hs'.trans hss')]
    exact hcompare s s' hs' hss' hres
  · let h : ℝ := blockLength κ γ
    have hh : 0 < h := zero_lt_one.trans_le (hHstar.trans hheight)
    have hC₀ : 0 ≤ C := zero_le_one.trans hC
    have hroot : 2 * C ≤ Real.sqrt h := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 * C by positivity)]
      apply Real.sqrt_le_sqrt
      calc
        (2 * C) ^ 2 = 4 * C ^ 2 := by ring
        _ ≤ h := (le_max_right _ _).trans hheight
    have hpRoot : p * (Real.sqrt γ * Real.sqrt h) ≤ c := by
      have hγh : 0 < γ * h := mul_pos hγ hh
      change p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) at hpmax
      rw [Real.rpow_neg hγh.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
        le_div_iff₀ (Real.sqrt_pos.mpr hγh)] at hpmax
      rw [← Real.sqrt_mul hγ.le]
      exact hpmax
    have hsmall : C * p * Real.sqrt γ ≤ 1 / 2 := by
      have H := (mul_le_mul_of_nonneg_left hroot
        (show 0 ≤ p * Real.sqrt γ by positivity)).trans (by simpa only [mul_assoc] using hpRoot)
      nlinarith only [H, hc₁]
    apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)).mp
    refine hsmall.trans_lt ?_
    have hlog := Real.lt_log_one_add_of_pos (x := 1) zero_lt_one
    norm_num at hlog ⊢
    exact (by norm_num : (1 / 2 : ℝ) < 2 / 3).trans hlog

end

end IntermittentField.Provider
