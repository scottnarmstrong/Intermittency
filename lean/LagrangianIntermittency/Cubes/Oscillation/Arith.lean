module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Real-number bookkeeping of the proof of Proposition 4.3 (*Lagrangian intermittency*) -/

public section

open scoped ENNReal

namespace LagrangianIntermittency

/-- `A_d(r')/r' ≤ (1 + 2/h) A_d(r)/r` for `r' = r h/(h - 1)`, `h ≥ 2`, and the resulting exponent
bound `A_d(r')/r' (H + C₁ B/h) ≤ A_d(r)/r (H + (2 + 2C₁) B/h)` when `0 ≤ H ≤ B`. -/
theorem liosc_exponent_le (d : ℕ) {r h H B C₁ : ℝ} (hr : 0 < r) (hh : 2 ≤ h) (hC : 0 ≤ C₁)
    (hH : 0 ≤ H) (hHB : H ≤ B) :
    AnomalousScaling.growthExponent d (r * h / (h - 1)) / (r * h / (h - 1)) * (H + C₁ / h * B) ≤
      AnomalousScaling.growthExponent d r / r * (H + (2 + 2 * C₁) / h * B) := by
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have hr' : 0 < r * h / (h - 1) := by positivity
  have hA (t : ℝ) (ht : 0 < t) :
      AnomalousScaling.growthExponent d t / t = (t + d) / (2 * (d + 2)) := by
    unfold AnomalousScaling.growthExponent
    field_simp
  rw [hA _ hr', hA _ hr]
  have hB : 0 ≤ B := hH.trans hHB
  have hcoef : (r * h / (h - 1) + d) / (2 * (d + 2)) ≤ (1 + 2 / h) * ((r + d) / (2 * (d + 2))) := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    have h1 : r * h / (h - 1) ≤ r * (1 + 2 / h) := by
      rw [div_le_iff₀ hh1]
      have : r * (1 + 2 / h) * (h - 1) = r * (h - 1 + 2 - 2 / h) := by field_simp; ring
      rw [this]
      have h2 : 2 / h ≤ 1 := by rw [div_le_one hh0]; exact hh
      nlinarith
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [mul_nonneg hd (show 0 ≤ 2 / h by positivity)]
  have hin : (1 + 2 / h) * (H + C₁ / h * B) ≤ H + (2 + 2 * C₁) / h * B := by
    have h2 : 2 / h ≤ 1 := by rw [div_le_one hh0]; exact hh
    have e : (1 + 2 / h) * (H + C₁ / h * B) = H + 2 / h * H + C₁ / h * B + 2 / h * (C₁ / h * B) := by
      ring
    have e2 : (2 + 2 * C₁) / h * B = 2 / h * B + C₁ / h * B + C₁ / h * B := by ring
    have h3 : 2 / h * H ≤ 2 / h * B := mul_le_mul_of_nonneg_left hHB (by positivity)
    have h4 : 2 / h * (C₁ / h * B) ≤ C₁ / h * B :=
      (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (one_mul _)
    nlinarith
  have hpos : 0 ≤ H + C₁ / h * B := by positivity
  calc _ ≤ (1 + 2 / h) * ((r + d) / (2 * (d + 2))) * (H + C₁ / h * B) :=
        mul_le_mul_of_nonneg_right hcoef hpos
    _ = ((r + d) / (2 * (d + 2))) * ((1 + 2 / h) * (H + C₁ / h * B)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hin (by positivity)

/-- `r h γ ≤ c₂` for `r ≤ (c/2) (γ h)^{-1/2}` and `γ h ≤ (2 c₂/c)²`. -/
theorem liosc_order_prod {c c₂ γ h r : ℝ} (hc : 0 < c) (hc₂ : 0 < c₂) (hγ : 0 < γ) (hh : 0 < h)
    (hγh : γ * h ≤ (2 * c₂ / c) ^ 2) (hr : r ≤ c / 2 * (γ * h) ^ (-(1 / 2 : ℝ))) :
    r * h * γ ≤ c₂ := by
  have hb : 0 < γ * h := by positivity
  have hs2 : Real.sqrt (γ * h) ^ 2 = γ * h := Real.sq_sqrt hb.le
  have hsle : Real.sqrt (γ * h) ≤ 2 * c₂ / c := Real.sqrt_le_iff.mpr ⟨by positivity, hγh⟩
  have hs : 0 < Real.sqrt (γ * h) := Real.sqrt_pos.mpr hb
  rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ hs] at hr
  generalize Real.sqrt (γ * h) = s at hs2 hsle hs hr
  calc r * h * γ = r * (γ * h) := by ring
    _ = r * s * s := by rw [← hs2]; ring
    _ ≤ c / 2 * s := mul_le_mul_of_nonneg_right hr hs.le
    _ ≤ c / 2 * (2 * c₂ / c) := by gcongr
    _ = c₂ := by field_simp

/-- From a bound on a `1/q`-th power of a lower integral to a bound on the integral. -/
theorem liosc_pow_of_root {X : ℝ≥0∞} {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    (h : X ^ (1 / q) ≤ ENNReal.ofReal b) : X ≤ ENNReal.ofReal (b ^ q) := by
  have := ENNReal.rpow_le_rpow h hq.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hb hq.le] at this

/-- The conjugate order `r' = r h/(h - 1)` of Step 3 and its properties. -/
theorem liosc_orders (d : ℕ) {c c₂ γ h r : ℝ} (hc : 0 < c) (hc₂ : 0 < c₂) (hγ : 0 < γ)
    (hr : 2 ≤ r) (hh : 2 ≤ h) (hγh : γ * h ≤ (2 * c₂ / c) ^ 2)
    (hrc : r ≤ c / 2 * (γ * h) ^ (-(1 / 2 : ℝ))) :
    ∃ r' : ℝ, r ≤ r' ∧ r' ≤ 2 * r ∧ r' ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) ∧
      1 / r = 1 / (r * h) + 1 / r' ∧ r * h * γ ≤ c₂ ∧ 1 ≤ r * h ∧
      ∀ H B C₁ : ℝ, 0 ≤ C₁ → 0 ≤ H → H ≤ B →
        AnomalousScaling.growthExponent d r' / r' * (H + C₁ / h * B) ≤
          AnomalousScaling.growthExponent d r / r * (H + (2 + 2 * C₁) / h * B) := by
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have hr0 : 0 < r := by linarith
  refine ⟨r * h / (h - 1), ?_, ?_, ?_, ?_, liosc_order_prod hc hc₂ hγ hh0 hγh hrc, ?_,
    fun H B C₁ hC hH hHB ↦ liosc_exponent_le d hr0 hh hC hH hHB⟩
  · rw [le_div_iff₀ hh1]; nlinarith
  · rw [div_le_iff₀ hh1]; nlinarith
  · have : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := by positivity
    have h2 : r * h / (h - 1) ≤ 2 * r := by rw [div_le_iff₀ hh1]; nlinarith
    nlinarith
  · field_simp; ring
  · nlinarith

end LagrangianIntermittency
