module

public import AnomalousScaling.Frozen.Defs.growthExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The numerical secant estimate for Theorem 3.15(c)

The two annealed exponent estimates of *The intermittent field*, at orders separated by `P / √h`,
yield the bound in `sections/11-large.tex:26–30` of *Quenched intermittency*.
-/

public section

open AnomalousScaling

namespace QuenchedIntermittency

/-- Two-sided bounds at the two orders give the lower secant estimate with
error coefficient `1/2 + C * (1 + d/2)`. -/
theorem qirough_secant_lower_bound (d : ℕ) {γ h P t C ξP ξt : ℝ} (hγ : 0 < γ)
    (hh : 1 < h) (hP : 2 ≤ P) (ht : 2 ≤ t) (hC : 0 ≤ C)
    (ht_eq : t = (1 - (Real.sqrt h)⁻¹) * P)
    (hξP : γ * growthExponent d P * (1 - C / h) ≤ ξP)
    (hξt : ξt ≤ γ * growthExponent d t * (1 + C / h)) :
    γ * P / (d + 2) * (1 - (1 / 2 + C * (1 + d / 2)) / Real.sqrt h) ≤
      (ξP - ξt) / (P - t) := by
  let r := Real.sqrt h
  have hr : 0 < r := Real.sqrt_pos.2 (zero_lt_one.trans hh)
  have hr2 : r ^ 2 = h := Real.sq_sqrt (zero_lt_one.trans hh).le
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd2 : (0 : ℝ) < d + 2 := by positivity
  have hgap : P - t = P / r := by rw [ht_eq]; change P - (1 - r⁻¹) * P = P / r; ring
  have hgap0 : 0 < P - t := by rw [hgap]; positivity
  have htP : t ≤ P := by linarith only [hgap0]
  have hmono : growthExponent d t ≤ growthExponent d P := by
    unfold growthExponent
    gcongr
  have hsum : growthExponent d P + growthExponent d t ≤ P * ((1 + d / 2) * P) / (d + 2) := by
    calc
      _ ≤ 2 * growthExponent d P := by linarith only [hmono]
      _ = P * (P + d) / (d + 2) := by unfold growthExponent; field_simp
      _ ≤ _ := by
        gcongr
        nlinarith only [mul_nonneg hd (show 0 ≤ P - 2 by linarith only [hP])]
  have hdiff : growthExponent d P - growthExponent d t =
      (P - t) * (P + t + d) / (2 * (d + 2)) := by unfold growthExponent; ring
  have hmain : γ * P / (d + 2) * (1 - 1 / (2 * r)) * (P - t) ≤
      γ * (growthExponent d P - growthExponent d t) := by
    rw [hdiff]
    have hiden : γ * P / (d + 2) * (1 - 1 / (2 * r)) * (P - t) =
        γ * ((P - t) * (P + t) / (2 * (d + 2))) := by
      rw [ht_eq]
      change _ = γ * ((P - (1 - r⁻¹) * P) * (P + (1 - r⁻¹) * P) / (2 * (d + 2)))
      field_simp
      ring
    rw [hiden]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd) hgap0.le) (by positivity)) hγ.le
  have herr : γ * (C / h) * (growthExponent d P + growthExponent d t) ≤
      γ * P / (d + 2) * (C * (1 + d / 2) / r) * (P - t) := by
    calc
      _ ≤ γ * (C / h) * (P * ((1 + d / 2) * P) / (d + 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by rw [hgap, ← hr2]; field_simp
  apply (le_div_iff₀ hgap0).2
  change γ * P / (d + 2) * (1 - (1 / 2 + C * (1 + d / 2)) / r) * (P - t) ≤ _
  calc
    _ = γ * P / (d + 2) * (1 - 1 / (2 * r)) * (P - t) -
        γ * P / (d + 2) * (C * (1 + d / 2) / r) * (P - t) := by ring
    _ ≤ γ * (growthExponent d P - growthExponent d t) -
        γ * (C / h) * (growthExponent d P + growthExponent d t) := sub_le_sub hmain herr
    _ = γ * growthExponent d P * (1 - C / h) -
        γ * growthExponent d t * (1 + C / h) := by ring
    _ ≤ _ := sub_le_sub hξP hξt

end QuenchedIntermittency
