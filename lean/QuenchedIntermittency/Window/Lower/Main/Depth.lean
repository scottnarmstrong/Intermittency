module

public import QuenchedIntermittency.Window.Lower.Net.Points

/-! # The number of independent local averages in Proposition 6.3

The choice of `C₆` in `sections/04-window.tex:71` absorbs the (p)-dependent loss
in the bound for (B_2) by the number of localization points.
-/

public section

namespace QuenchedIntermittency.Window

/-- At the depth prescribed in (e.lower.range), the factor `(d * C₅)^p` in the
Chebyshev bound is absorbed by the number of localization points. Here `l` is the
scale of the inner cube of the full window, as in `qiwinlowA_points_card`. -/
theorem qiwinlowB_depth_card_of_nonneg {d : ℕ} (hd : 2 ≤ d) {C₅ p : ℝ} (hC₅ : 1 ≤ C₅) (hp : 0 ≤ p)
    {h : ℤ} (hh : 0 < h) (l : ℤ) (zQ uJ : Fin d → ℤ) :
    let C₆ := max 10 (2 / (d : ℝ) * Real.logb 3 (100 * d * C₅))
    let lp := l - max 2 ⌈C₆ * p / (h : ℝ)⌉ * h
    lp ≤ l - 5 → 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - lp).toNat →
    4 * ((d : ℝ) * C₅) ^ p / ((qiwinlowA_points l lp zQ uJ).ncard : ℝ) ≤
      4 * (qiwinlowA_density d)⁻¹ * (3 : ℝ) ^ (-((d : ℤ) * h)) := by
  intro C₆ lp hlp hbig
  let K : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉
  have hhR : 0 < (h : ℝ) := Int.cast_pos.mpr hh
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK₁ : (2 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (le_max_left (2 : ℤ) ⌈C₆ * p / (h : ℝ)⌉)
  have hK₂ : C₆ * p / (h : ℝ) ≤ (K : ℝ) :=
    (Int.le_ceil _).trans (Int.cast_le.mpr (le_max_right _ _))
  have hlarge : (h : ℝ) + C₆ * p / 2 ≤ (K : ℝ) * h := by
    rw [div_le_iff₀ hhR] at hK₂
    linarith only [hK₂, mul_le_mul_of_nonneg_right hK₁ hhR.le]
  have hlog : Real.logb 3 (100 * d * C₅) ≤ (d : ℝ) * C₆ / 2 := by
    have H := mul_le_mul_of_nonneg_left (le_max_right 10 (2 / (d : ℝ) *
      Real.logb 3 (100 * d * C₅))) hdR.le
    have he : (d : ℝ) * (2 / (d : ℝ) * Real.logb 3 (100 * d * C₅)) =
        2 * Real.logb 3 (100 * d * C₅) := by field_simp
    rw [he] at H
    change 2 * Real.logb 3 (100 * d * C₅) ≤ (d : ℝ) * C₆ at H
    linarith only [H]
  have hexp : (d : ℝ) * h + p * Real.logb 3 (100 * d * C₅) ≤
      ((d : ℤ) * (l - lp) : ℤ) := by
    have hgap : ((l - lp : ℤ) : ℝ) = (K : ℝ) * h := by
      have : l - lp = K * h := by dsimp only [lp, K]; ring
      rw [this, Int.cast_mul]
    rw [Int.cast_mul, Int.cast_natCast, hgap]
    nlinarith only [mul_le_mul_of_nonneg_left hlog hp,
      mul_le_mul_of_nonneg_left hlarge hdR.le]
  have hpow : (3 : ℝ) ^ ((d : ℤ) * h) * ((d : ℝ) * C₅) ^ p ≤
      ((3 : ℝ) ^ (l - lp)) ^ d := by
    calc
      _ ≤ (3 : ℝ) ^ ((d : ℤ) * h) * (100 * d * C₅) ^ p := by
        gcongr
        have hdc : 0 ≤ (d : ℝ) * C₅ := by positivity
        nlinarith only [hdc]
      _ = (3 : ℝ) ^ ((d : ℝ) * h + p * Real.logb 3 (100 * d * C₅)) := by
        rw [Real.rpow_add (by norm_num), mul_comm p,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) (Real.logb 3 (100 * d * C₅)) p,
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          ← Real.rpow_intCast (3 : ℝ) ((d : ℤ) * h), Int.cast_mul, Int.cast_natCast]
      _ ≤ (3 : ℝ) ^ (((d : ℤ) * (l - lp) : ℤ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = _ := by
        rw [Real.rpow_intCast, mul_comm, zpow_mul, zpow_natCast]
  let N := (qiwinlowA_points l lp zQ uJ).ncard
  let c := qiwinlowA_density d
  have hc : 0 < c := qiwinlowA_density_pos d
  have hn := qiwinlowA_points_card hd hlp hbig zQ uJ
  have hN : 0 < (N : ℝ) := (mul_pos hc (pow_pos (zpow_pos (by norm_num) _) d)).trans_le hn
  have hz : 0 < (3 : ℝ) ^ ((d : ℤ) * h) := zpow_pos (by norm_num) _
  have hbound : c * ((3 : ℝ) ^ ((d : ℤ) * h) * ((d : ℝ) * C₅) ^ p) ≤ N :=
    (mul_le_mul_of_nonneg_left hpow hc.le).trans hn
  change _ ≤ 4 * c⁻¹ * _
  rw [zpow_neg, div_le_iff₀ hN]
  have he : 4 * c⁻¹ * ((3 : ℝ) ^ ((d : ℤ) * h))⁻¹ * (N : ℝ) =
      4 * (N / (c * (3 : ℝ) ^ ((d : ℤ) * h))) := by field_simp
  rw [he]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (mul_pos hc hz)).2 ?_) (by norm_num)
  convert hbound using 1; ring

/-- At the depth prescribed in (e.lower.range), the factor `(d * C₅)^p` in the
Chebyshev bound is absorbed by the number of localization points. Here `l` is the
scale of the inner cube of the full window, as in `qiwinlowA_points_card`. -/
theorem qiwinlowB_depth_card {d : ℕ} (hd : 2 ≤ d) {C₅ p : ℝ} (hC₅ : 1 ≤ C₅) (hp : 2 ≤ p)
    {h : ℤ} (hh : 0 < h) (l : ℤ) (zQ uJ : Fin d → ℤ) :
    let C₆ := max 10 (2 / (d : ℝ) * Real.logb 3 (100 * d * C₅))
    let lp := l - max 2 ⌈C₆ * p / (h : ℝ)⌉ * h
    lp ≤ l - 5 → 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - lp).toNat →
    4 * ((d : ℝ) * C₅) ^ p / ((qiwinlowA_points l lp zQ uJ).ncard : ℝ) ≤
      4 * (qiwinlowA_density d)⁻¹ * (3 : ℝ) ^ (-((d : ℤ) * h)) :=
  qiwinlowB_depth_card_of_nonneg hd hC₅ (zero_le_two.trans hp) hh l zQ uJ

end QuenchedIntermittency.Window
