module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.CellPair
import AnomalousScaling.Root.Defs.Expansion

/-!
# The size of the error terms

Section 11, Step 6h(5) (`12-order.tex:400`). `exists_factor_small`: with a small constant `κ`, the three error
terms of (e.ord6.cell), after the conditional means, are together at most half of the main term. The profile
of the canonical error is `2 C_t √(pγ) ≤ 2 C_t γ^{1/8}`, that of the count exponential is `4 e^{C_X}` with the
factor `γ^{1/16}`, and the last one is `1` with the factor `2κ`.
-/

public section

open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open QuenchedIntermittency.OrderLowerCopy
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

private theorem exists_small_rpow (P : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → P * γ ^ a ≤ t := by
  have hP : 0 < |P| + 1 := by positivity
  refine ⟨(t / (|P| + 1)) ^ (1 / a), by positivity, fun γ hγ hle ↦ ?_⟩
  have h1 : γ ^ a ≤ t / (|P| + 1) := by
    refine (Real.rpow_le_rpow hγ.le hle ha.le).trans_eq ?_
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one]
  have h2 : 0 ≤ γ ^ a := by positivity
  calc P * γ ^ a ≤ (|P| + 1) * γ ^ a :=
        mul_le_mul_of_nonneg_right (by linarith only [le_abs_self P]) h2
    _ ≤ (|P| + 1) * (t / (|P| + 1)) := mul_le_mul_of_nonneg_left h1 hP.le
    _ = t := mul_div_cancel₀ _ hP.ne'

/-- One term. -/
private theorem term_le {f C π D t p : ℝ} (hf : 0 ≤ f) (hC : 0 ≤ C) (hπ : 0 ≤ π) (hD : 0 < D) (hp : 0 ≤ p)
    (h : f * (C * π) * D ^ (3 / 2 : ℝ) ≤ t) {P : ℝ≥0∞} (hP : P ≤ ENNReal.ofReal π) :
    ENNReal.ofReal (f ^ p) * (ENNReal.ofReal C * P) ^ p ≤
      ENNReal.ofReal (t ^ p * D ^ (-(3 / 2 * p))) := by
  have h1 : f * (C * π) ≤ t * D ^ (-(3 / 2) : ℝ) := by
    rw [Real.rpow_neg hD.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h
  calc _ ≤ ENNReal.ofReal (f ^ p) * ENNReal.ofReal (C * π) ^ p := by
        rw [ENNReal.ofReal_mul hC]
        exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hP) hp)
    _ = ENNReal.ofReal ((f * (C * π)) ^ p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp, ← ENNReal.ofReal_mul (by positivity),
          ← Real.mul_rpow hf (by positivity)]
    _ ≤ ENNReal.ofReal ((t * D ^ (-(3 / 2) : ℝ)) ^ p) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) h1 hp)
    _ = _ := by
        have ht : 0 ≤ t := le_trans (by positivity) h
        rw [Real.mul_rpow ht (by positivity), ← Real.rpow_mul hD.le]
        congr 3
        ring

/-- **The error terms are small** (`12-order.tex:400`). -/
theorem exists_factor_small (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) {C Ct CX e₁ κ cT : ℝ}
    (hC : 0 ≤ C) (hCt : 0 ≤ Ct) (he₁ : 0 < e₁) (hκ : 0 < κ) (hcT : 0 ≤ cT) (hcT₁ : cT ≤ 1)
    (hκC : 2 * κ * (C * 1) * (d : ℝ) ^ (3 / 2 : ℝ) ≤ 1 / (600 * d ^ 2)) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ h : ℕ, (h : ℤ) = blockLength (3 / 4) γ →
      ∀ p : ℝ, 2 ≤ p → Real.sqrt (p * γ) ≤ γ ^ (1 / 8 : ℝ) →
      (∑ i, ENNReal.ofReal (pairFactor d e₁ κ γ i ^ p) * (ENNReal.ofReal C *
          (rootIndex i).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h))) ^ p) *
          (100 * d ^ 2) * ENNReal.ofReal ((d : ℝ) ^ p) ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) := by
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_neZero d
  have hχ : 0 ≤ Real.sqrt d * chiConstant d := by unfold chiConstant; positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (600 * d ^ 2) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    linarith only [one_le_pow₀ hd1 (n := 2)]
  rw [← ht] at hκC
  obtain ⟨γ₁, hγ₁, h1⟩ := tProfile_rStar_le (show (2 / 3 : ℝ) < 3 / 4 by norm_num) hc
  obtain ⟨γ₂, hγ₂, h2⟩ := exists_small_rpow
    (Real.sqrt d * chiConstant d / e₁ * (C * (2 * Ct)) * (d : ℝ) ^ (3 / 2 : ℝ))
    (show (0 : ℝ) < 1 / 8 by norm_num) ht0
  obtain ⟨γ₃, hγ₃, h3⟩ := exists_small_rpow
    (Real.sqrt d * chiConstant d * (C * (4 * Real.exp CX)) * (d : ℝ) ^ (3 / 2 : ℝ))
    (show (0 : ℝ) < 1 / 16 by norm_num) ht0
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), fun γ hγ hle h hh p hp hpγ ↦ ?_⟩
  obtain ⟨hle1, hle⟩ := le_min_iff.1 hle
  obtain ⟨hle2, hle3⟩ := le_min_iff.1 hle
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have e0 := term_le (f := pairFactor d e₁ κ γ 0) (t := t) (D := d) (p := p)
    (P := (rootIndex 0).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h)))
    (show 0 ≤ Real.sqrt d * chiConstant d / e₁ by positivity) hC
    (show 0 ≤ 2 * Ct * γ ^ (1 / 8 : ℝ) by positivity) hd0 hp0 (by
      refine le_trans (le_of_eq ?_) (h2 γ hγ hle2)
      change Real.sqrt d * chiConstant d / e₁ * _ * _ = _
      ring) (by
      rw [rootIndex_profile_zero, radiusProfile, pow_zero, one_mul]
      exact ENNReal.ofReal_le_ofReal ((h1 γ hγ hle1 h hh cT hcT hcT₁ Ct p hCt hp).trans
        (mul_le_mul_of_nonneg_left hpγ (by positivity))))
  have e1 := term_le (f := pairFactor d e₁ κ γ 1) (t := t) (D := d) (p := p)
    (P := (rootIndex 1).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h)))
    (show 0 ≤ Real.sqrt d * chiConstant d / γ ^ (-(1 / 16) : ℝ) by positivity) hC
    (show 0 ≤ 4 * Real.exp CX by positivity) hd0 hp0 (by
      refine le_trans (le_of_eq ?_) (h3 γ hγ hle3)
      change Real.sqrt d * chiConstant d / γ ^ (-(1 / 16) : ℝ) * _ * _ = _
      rw [Real.rpow_neg hγ.le, div_inv_eq_mul]
      ring) (by
      rw [rootIndex_profile_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat])
  have e2 := term_le (f := pairFactor d e₁ κ γ 2) (t := t) (D := d) (p := p)
    (P := (rootIndex 2).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h)))
    (show 0 ≤ 2 * κ by positivity) hC zero_le_one hd0 hp0 hκC (by
      rw [rootIndex_profile_two, ENNReal.ofReal_one])
  have hreal : 3 * (t ^ p * (d : ℝ) ^ (-(3 / 2 * p))) * (100 * d ^ 2) * (d : ℝ) ^ p ≤
      1 / 2 * (d : ℝ) ^ (-p / 2) := by
    have h4 : (d : ℝ) ^ (-(3 / 2 * p)) * (d : ℝ) ^ p = (d : ℝ) ^ (-p / 2) := by
      rw [← Real.rpow_add hd0]; congr 1; ring
    have h5 : t ^ p ≤ t := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (one_le_two.trans hp)
    have h6 : 3 * t * (100 * d ^ 2) = 1 / 2 := by rw [ht]; field_simp; norm_num
    calc _ = 3 * t ^ p * (100 * d ^ 2) * ((d : ℝ) ^ (-(3 / 2 * p)) * (d : ℝ) ^ p) := by ring
      _ ≤ 3 * t * (100 * d ^ 2) * ((d : ℝ) ^ (-(3 / 2 * p)) * (d : ℝ) ^ p) := by gcongr
      _ = _ := by rw [h4, h6]
  have hD2 : (100 * d ^ 2 : ℝ≥0∞) = ENNReal.ofReal (100 * d ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hd0.le, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
  rw [Fin.sum_univ_three, hD2, ← ENNReal.ofReal_mul (by norm_num)]
  refine le_trans (mul_le_mul' (mul_le_mul' (add_le_add (add_le_add e0 e1) e2) le_rfl) le_rfl) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring)) hreal)

end QuenchedIntermittency.OrderLowerFinal
