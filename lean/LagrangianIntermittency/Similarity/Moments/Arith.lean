module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.blockLength
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real-number bookkeeping for Theorem 3.9 (`04-similarity.tex:28-43`)

The exponents `A_d(2q)`, `θ = 1 - 1/h`, the order `4 q h γ ≤ √(γ h)` and the two final estimates of
Step 1 (the lower bound) and Step 2 (the upper bound).
-/

public section

open AnomalousScaling

namespace LagrangianIntermittency

/-- `q ≤ c (γ h)^{-1/2}` gives `q h γ ≤ c √(γ h)`. -/
theorem limomA_order {q c γ h : ℝ} (hγh : 0 < γ * h)
    (hq : q ≤ c * (γ * h) ^ (-(1 / 2 : ℝ))) : q * h * γ ≤ c * Real.sqrt (γ * h) := by
  have hs : 0 < Real.sqrt (γ * h) := Real.sqrt_pos.2 hγh
  have e : (γ * h) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (γ * h))⁻¹ := by
    rw [Real.rpow_neg hγh.le, Real.sqrt_eq_rpow]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ hs] at hq
  have h2 : Real.sqrt (γ * h) * Real.sqrt (γ * h) = γ * h := Real.mul_self_sqrt hγh.le
  calc q * h * γ = q * Real.sqrt (γ * h) * Real.sqrt (γ * h) := by rw [mul_assoc q (Real.sqrt (γ * h)) (Real.sqrt (γ * h)), h2]; ring
    _ ≤ c * Real.sqrt (γ * h) := mul_le_mul_of_nonneg_right hq hs.le

/-- `A_d(2 q θ) = θ (A_d(2 q) - 2 q²/(h (d + 2)))` for `θ = 1 - 1/h`. -/
theorem limomA_growth_theta (d : ℕ) {h : ℝ} (hh : h ≠ 0) (q : ℝ) :
    growthExponent d (2 * (q * (1 - 1 / h))) =
      (1 - 1 / h) * (growthExponent d (2 * q) - 2 * q ^ 2 / (h * (d + 2))) := by
  unfold growthExponent
  have : (d : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Step 1 (`pθ ≥ 2`): from `log X ≤ θ log Z + q log 8` and the lower bound on `log X`. -/
theorem limomA_arith_lower {d : ℕ} (hd : 2 ≤ d) {h q Λ C CR X LZ : ℝ} (hh : 2 ≤ h) (hq : 1 ≤ q)
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hθ : 1 ≤ q * (1 - 1 / h))
    (hX : |X - growthExponent d (2 * (q * (1 - 1 / h))) * Λ| ≤
      C * (2 * (q * (1 - 1 / h))) + CR * (2 * (q * (1 - 1 / h))) ^ 2 * Λ / h)
    (hXZ : X ≤ (1 - 1 / h) * LZ + q * Real.log 8) :
    growthExponent d (2 * q) * Λ -
        ((1 / 2 + 8 * CR) * (q ^ 2 * Λ / h) + (4 * C + 2 * Real.log 8) * q) ≤ LZ := by
  have hh0 : 0 < h := by linarith
  set θ : ℝ := 1 - 1 / h with hθdef
  have hθ1 : θ ≤ 1 := sub_le_self _ (by positivity)
  have hθ2 : 1 / 2 ≤ θ := by
    rw [hθdef]; have : 1 / h ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh
    linarith
  have hθ0 : 0 < θ := by linarith
  have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hd4 : (4 : ℝ) ≤ d + 2 := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                   linarith
  have hq0 : 0 < q := by linarith
  have hA := limomA_growth_theta d hh0.ne' q
  rw [← hθdef] at hA
  set Aq := growthExponent d (2 * q) with hAq
  set T : ℝ := 2 * q ^ 2 / (h * (d + 2)) with hT
  set N : ℝ := C * (2 * (q * θ)) + CR * (2 * (q * θ)) ^ 2 * Λ / h + q * Real.log 8 with hN
  have hqθ : q * θ ≤ q := mul_le_of_le_one_right hq0.le hθ1
  have hqθ0 : 0 ≤ q * θ := zero_le_one.trans hθ
  have hN0 : 0 ≤ N := by positivity
  have h1 := (abs_le.1 hX).1
  rw [hA] at h1
  have h2 : N ≤ θ * (2 * N) := by
    calc N = (1 / 2) * (2 * N) := by ring
      _ ≤ θ * (2 * N) := mul_le_mul_of_nonneg_right hθ2 (by positivity)
  have h3 : Aq * Λ - T * Λ - 2 * N ≤ LZ := by
    apply le_of_mul_le_mul_left ?_ hθ0
    rw [hN] at h2 ⊢
    linarith only [h1, hXZ, h2]
  have hT' : T * Λ ≤ 1 / 2 * (q ^ 2 * Λ / h) := by
    rw [hT]
    have : 2 * q ^ 2 / (h * (d + 2)) ≤ 1 / 2 * (q ^ 2 / h) := by
      rw [mul_comm h, ← div_div]
      calc
        2 * q ^ 2 / (d + 2) / h ≤ (2 * q ^ 2 / 4) / h := by gcongr
        _ = _ := by ring
    calc 2 * q ^ 2 / (h * (d + 2)) * Λ ≤ 1 / 2 * (q ^ 2 / h) * Λ :=
          mul_le_mul_of_nonneg_right this hΛ
      _ = _ := by ring
  have hN' : 2 * N ≤ 8 * CR * (q ^ 2 * Λ / h) + (4 * C + 2 * Real.log 8) * q := by
    have e1 : C * (2 * (q * θ)) ≤ C * (2 * q) := by gcongr
    have e2 : CR * (2 * (q * θ)) ^ 2 * Λ / h ≤ CR * (2 * q) ^ 2 * Λ / h := by gcongr
    have e3 : CR * (2 * q) ^ 2 * Λ / h = 4 * CR * (q ^ 2 * Λ / h) := by ring
    rw [hN]
    rw [e3] at e2
    linarith only [e1, e2]
  linarith only [h3, hT', hN']

/-- Step 1 (`p θ < 2`): `q ≤ h/(h-1)` makes `A_d(2q) - q` of order `q²/h`. -/
theorem limomA_arith_jensen {d : ℕ} (hd : 2 ≤ d) {h q Λ LZ K₁ K₂ : ℝ} (hh : 2 ≤ h) (hq : 1 ≤ q)
    (hΛ : 0 ≤ Λ) (hθ : q * (1 - 1 / h) < 1) (hK₁ : 2 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hLZ : q * (Λ - 2) ≤ LZ) :
    growthExponent d (2 * q) * Λ - (K₂ * (q ^ 2 * Λ / h) + K₁ * q) ≤ LZ := by
  have hh0 : 0 < h := by linarith
  have hd4 : (4 : ℝ) ≤ d + 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq1 : q - 1 ≤ 2 / h := by
    have h1 : q * (h - 1) < h := by
      have : q * (1 - 1 / h) = q * (h - 1) / h := by field_simp
      rw [this, div_lt_one hh0] at hθ; exact hθ
    rw [le_div_iff₀ hh0]
    have hm := mul_le_mul_of_nonneg_left (show h ≤ 2 * (h - 1) by linarith only [hh]) (sub_nonneg.mpr hq)
    linarith only [hm, h1]
  have hA : growthExponent d (2 * q) = q + 2 * q * (q - 1) / (d + 2) := by
    unfold growthExponent; field_simp; ring
  have h2 : (growthExponent d (2 * q) - q) * Λ ≤ q ^ 2 * Λ / h := by
    rw [hA, add_sub_cancel_left]
    have : 2 * q * (q - 1) / (d + 2) ≤ q ^ 2 / h := by
      rw [div_le_div_iff₀ (by positivity) hh0]
      have h5 : (q - 1) * h ≤ 2 := by rwa [le_div_iff₀ hh0] at hq1
      have hq0 : 0 ≤ q := zero_le_one.trans hq
      have hqq : q ≤ q ^ 2 := by simpa only [pow_two] using le_mul_of_one_le_right hq0 hq
      calc
        2 * q * (q - 1) * h = 2 * q * ((q - 1) * h) := by ring
        _ ≤ 2 * q * 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = q * 4 := by ring
        _ ≤ q ^ 2 * (d + 2) := mul_le_mul hqq hd4 (by norm_num) (sq_nonneg q)
    calc 2 * q * (q - 1) / (d + 2) * Λ ≤ q ^ 2 / h * Λ := mul_le_mul_of_nonneg_right this hΛ
      _ = _ := by ring
  have h3 : 0 ≤ q ^ 2 * Λ / h := by positivity
  have e1 := mul_le_mul_of_nonneg_right hK₂ h3
  have e2 := mul_le_mul_of_nonneg_right hK₁ (by positivity : 0 ≤ q)
  linarith only [h2, hLZ, e1, e2]

/-- Step 2: the exponent `2 q A_d(r')/r'`, `r' = 2 q h/(h - 1)`, and the final bound on `log Z`. -/
theorem limomA_arith_upper {d : ℕ} (hd : 2 ≤ d) {h q Λ Λ'' R Cc L0 LZ : ℝ} (hh : 2 ≤ h) (hq : 1 ≤ q)
    (hΛ : 0 ≤ Λ) (hCc : 0 ≤ Cc) (hR : 0 ≤ R) (hΛ''Λ : Λ'' ≤ Λ * (1 + Cc * (1 + R) / h))
    (hLZ : LZ ≤ q * L0 + 2 * q * (growthExponent d (2 * q * h / (h - 1)) / (2 * q * h / (h - 1))) * Λ'') :
    LZ ≤ growthExponent d (2 * q) * Λ + L0 * q + (1 + 2 * Cc * (1 + R)) * (q ^ 2 * Λ / h) := by
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have hd4 : (4 : ℝ) ≤ d + 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq0 : 0 < q := by linarith
  have hid : 2 * q * (growthExponent d (2 * q * h / (h - 1)) / (2 * q * h / (h - 1))) =
      growthExponent d (2 * q) + 2 * q ^ 2 / ((h - 1) * (d + 2)) := by
    unfold growthExponent
    have : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  have hδ : 2 * q ^ 2 / ((h - 1) * (d + 2)) ≤ q ^ 2 / h := by
    rw [div_le_div_iff₀ (by positivity) hh0]
    have hden : 2 * h ≤ (h - 1) * (d + 2) := by
      calc
        2 * h ≤ (h - 1) * 4 := by linarith only [hh]
        _ ≤ _ := mul_le_mul_of_nonneg_left hd4 hh1.le
    calc
      2 * q ^ 2 * h = q ^ 2 * (2 * h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (sq_nonneg q)
  have hδ0 : 0 ≤ 2 * q ^ 2 / ((h - 1) * (d + 2)) := by positivity
  have hAq : growthExponent d (2 * q) ≤ q ^ 2 := by
    unfold growthExponent
    rw [div_le_iff₀ (by positivity)]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hqd : (d : ℝ) ≤ q * d := le_mul_of_one_le_left hd0 hq
    have hsum : 2 * q + d ≤ q * (d + 2) := by linarith only [hqd]
    calc
      2 * q * (2 * q + d) ≤ 2 * q * (q * (d + 2)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  have hA0 : 0 ≤ growthExponent d (2 * q) := by unfold growthExponent; positivity
  have hqh : q ^ 2 / h ≤ q ^ 2 := by
    exact div_le_self (sq_nonneg q) (by linarith only [hh])
  rw [hid] at hLZ
  set δ := 2 * q ^ 2 / ((h - 1) * (d + 2)) with hδdef
  have hE : growthExponent d (2 * q) + δ ≤ 2 * q ^ 2 := by linarith
  calc LZ ≤ q * L0 + (growthExponent d (2 * q) + δ) * Λ'' := hLZ
    _ ≤ q * L0 + (growthExponent d (2 * q) + δ) * (Λ * (1 + Cc * (1 + R) / h)) := by
        gcongr
    _ = q * L0 + growthExponent d (2 * q) * Λ + δ * Λ +
          (growthExponent d (2 * q) + δ) * Λ * (Cc * (1 + R) / h) := by ring
    _ ≤ _ := by
        have e1 : δ * Λ ≤ q ^ 2 * Λ / h := by
          calc δ * Λ ≤ q ^ 2 / h * Λ := mul_le_mul_of_nonneg_right hδ hΛ
            _ = _ := by ring
        have e2 : (growthExponent d (2 * q) + δ) * Λ * (Cc * (1 + R) / h) ≤
            2 * q ^ 2 * Λ * (Cc * (1 + R) / h) := by
          gcongr
        have e3 : 2 * q ^ 2 * Λ * (Cc * (1 + R) / h) = 2 * Cc * (1 + R) * (q ^ 2 * Λ / h) := by ring
        linarith only [e1, e2, e3]

open scoped ENNReal in
/-- Step 1 (`pθ ≥ 2`): from `X ≤ Z^θ 8^{qθ}` and `|log X - A_d(2qθ) Λ| ≤ …` to the lower bound on `log Z`. -/
theorem limomA_log_holder {d : ℕ} (hd : 2 ≤ d) {X Z : ℝ≥0∞} {h q Λ C CR : ℝ} (hh : 2 ≤ h)
    (hq : 1 ≤ q) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hθ : 1 ≤ q * (1 - 1 / h))
    (hX0 : 0 < X) (hXtop : X < ⊤)
    (hXle : X ≤ ENNReal.ofReal (Z.toReal ^ (1 - 1 / h) * 8 ^ (q * (1 - 1 / h))))
    (hXabs : |Real.log X.toReal - growthExponent d (2 * (q * (1 - 1 / h))) * Λ| ≤
      C * (2 * (q * (1 - 1 / h))) + CR * (2 * (q * (1 - 1 / h))) ^ 2 * Λ / h) :
    0 < Z ∧ growthExponent d (2 * q) * Λ -
        ((1 / 2 + 8 * CR) * (q ^ 2 * Λ / h) + (4 * C + 2 * Real.log 8) * q) ≤ Real.log Z.toReal := by
  have hh0 : 0 < h := by linarith
  have hθ0 : 0 < 1 - 1 / h := by
    have : 1 / h ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh
    linarith
  have hθ1 : 1 - 1 / h ≤ 1 := by
    have : 0 < 1 / h := by positivity
    linarith
  have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hq0 : 0 < q := by linarith
  have hXr : 0 < X.toReal := ENNReal.toReal_pos hX0.ne' hXtop.ne
  have hXle' := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hXle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have hZr0 : 0 < Z.toReal := by
    by_contra hcon
    have h0 : Z.toReal = 0 := le_antisymm (not_lt.1 hcon) ENNReal.toReal_nonneg
    rw [h0, Real.zero_rpow hθ0.ne', zero_mul] at hXle'
    linarith
  refine ⟨(ENNReal.toReal_pos_iff.1 hZr0).1, ?_⟩
  have hlog := Real.log_le_log hXr hXle'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hZr0,
    Real.log_rpow (by norm_num)] at hlog
  have hXZ : Real.log X.toReal ≤ (1 - 1 / h) * Real.log Z.toReal + q * Real.log 8 :=
    hlog.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hq0.le hθ1) hl8) _)
  exact limomA_arith_lower hd hh hq hΛ hC hCR hθ hXabs hXZ

open scoped ENNReal in
/-- Step 1 (`pθ < 2`): Jensen's inequality `Z ≥ (σ̄_m/(2σ̄_n))^q` and `|log (σ̄_m/σ̄_n) - Λ| ≤ 1`. -/
theorem limomA_log_jensen {d : ℕ} (hd : 2 ≤ d) {Z : ℝ≥0∞} {h q Λ a K₁ K₂ : ℝ} (hh : 2 ≤ h)
    (hq : 1 ≤ q) (hΛ : 0 ≤ Λ) (hθ : q * (1 - 1 / h) < 1) (hK₁ : 2 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hfin : Z ≠ ⊤) (ha : 0 < a) (hZ : ENNReal.ofReal ((a / 2) ^ q) ≤ Z)
    (hlog : |Real.log a - Λ| ≤ 1) :
    0 < Z ∧ growthExponent d (2 * q) * Λ - (K₂ * (q ^ 2 * Λ / h) + K₁ * q) ≤ Real.log Z.toReal := by
  have hq0 : 0 < q := by linarith
  have hZr : (a / 2) ^ q ≤ Z.toReal := by
    have := ENNReal.toReal_mono hfin hZ
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hpos : 0 < (a / 2) ^ q := by positivity
  refine ⟨(ENNReal.toReal_pos_iff.1 (hpos.trans_le hZr)).1, ?_⟩
  have hl := Real.log_le_log hpos hZr
  rw [Real.log_rpow (by positivity), Real.log_div ha.ne' (by norm_num)] at hl
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  exact limomA_arith_jensen hd hh hq hΛ hθ hK₁ hK₂ (hl.trans' (mul_le_mul_of_nonneg_left
    (by linarith [(abs_le.1 hlog).1]) hq0.le))

end LagrangianIntermittency
