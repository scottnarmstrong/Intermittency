module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Algsuperdiff.Section4.Probability.ScalesConcentration.Statement

/-! # The integer moment order in AZ 05:274 and 05:280 -/

public section

open Algsuperdiff.Section4.Probability.ScalesConcentration

namespace AnomalousScaling

theorem count_rpow_inv_le_two {q : ℕ} (hq : 0 < (q : ℝ)) :
    (q : ℝ) ^ ((q : ℝ)⁻¹) ≤ 2 := by
  apply (Real.rpow_inv_le_iff_of_pos hq.le (by norm_num) hq).2
  rw [Real.rpow_natCast]
  have hpow (n : ℕ) : n ≤ 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hp : 0 < 2 ^ n := pow_pos (by decide) _
      rw [pow_succ]
      omega
  exact_mod_cast hpow q

/-- Choose the moment and density constants before the shell exponent and
density. The constants H and A come from the homogenization moment range
and the column moment bound, respectively. -/
theorem pre_count_moment_order (d : ℕ) (hd : 1 ≤ d) (H A t : ℝ)
    (hH : 0 < H) (hA : 0 < A) (ht : 0 < t) :
    ∃ Cq C γ₀ : ℝ, 1 ≤ Cq ∧ 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        let q := (⌊(Cq * γ)⁻¹⌋₊ : ℝ)
        2 * d / (1 / 256 : ℝ) ≤ q ∧
        2 * q ≤ (H * γ)⁻¹ ∧
        (∀ ϑ ∈ Set.Icc (C * γ) 1,
          2 / q ≤ ϑ / 4 ∧
          9 * (1 / 256 : ℝ)⁻¹ * Cstar ^ (1 / q) * (ϑ / 8) ^ (-1 / q) *
            (A * q * γ) ≤ t ∧
          ϑ / (C * γ) ≤ (1 / 256 : ℝ) * q * ϑ / 96) := by
  let s : ℝ := 1 / 256
  let L : ℝ := 2 * d / s
  let K := max 1 Cstar
  let D := 18 * s⁻¹ * K * A
  let Cq := max (max 1 (2 * H)) (D / t)
  let C := max (16 * Cq) (192 * Cq / s)
  let γ₀ := (2 * Cq * (L + 1))⁻¹
  have hs : 0 < s := by norm_num [s]
  have hL : 1 ≤ L := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [L, s]
    linarith only [hd']
  have hK : 1 ≤ K := le_max_left ..
  have hCq : 1 ≤ Cq := (le_max_left ..).trans (le_max_left ..)
  have hCq₀ := zero_lt_one.trans_le hCq
  have hC₁ : 16 * Cq ≤ C := le_max_left ..
  have hC₂ : 192 * Cq / s ≤ C := le_max_right ..
  have hC : 1 ≤ C := (by linarith only [hCq] : (1 : ℝ) ≤ 16 * Cq).trans hC₁
  refine ⟨Cq, C, γ₀, hCq, hC, by dsimp [γ₀]; positivity, ?_⟩
  intro γ hγ hγ₀ q
  have hCγ : 0 < Cq * γ := mul_pos hCq₀ hγ
  have hW : 2 * (L + 1) ≤ (Cq * γ)⁻¹ := by
    rw [← one_div, le_div_iff₀ hCγ]
    have hpos : 0 < 2 * Cq * (L + 1) := by positivity
    have hg : γ * (2 * Cq * (L + 1)) ≤ 1 :=
      (le_div_iff₀ hpos).1 (by simpa only [one_div] using hγ₀)
    calc
      _ = γ * (2 * Cq * (L + 1)) := by ring
      _ ≤ _ := hg
  have hfloor₁ : q ≤ (Cq * γ)⁻¹ := Nat.floor_le (inv_nonneg.2 hCγ.le)
  have hfloor₂ : (Cq * γ)⁻¹ < q + 1 := Nat.lt_floor_add_one _
  have hqL : L ≤ q := by linarith only [hW, hfloor₂, hL]
  have hq : 0 < q := zero_lt_one.trans_le (hL.trans hqL)
  have hlo : (2 * (Cq * γ))⁻¹ ≤ q := by
    have he : (2 * (Cq * γ))⁻¹ = (Cq * γ)⁻¹ / 2 := by ring
    rw [he]
    linarith only [hW, hfloor₂, hL]
  have hqγ : q * γ ≤ Cq⁻¹ := by
    have he := mul_le_mul_of_nonneg_right hfloor₁ hγ.le
    rwa [mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hγ.ne', one_mul] at he
  have htwoH : 2 * H ≤ Cq := (le_max_right ..).trans (le_max_left ..)
  have hn : 2 * q ≤ (H * γ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (mul_pos hH hγ)]
    have hh := mul_le_mul_of_nonneg_right htwoH (show 0 ≤ q * γ by positivity)
    have h' := mul_le_mul_of_nonneg_left hqγ hCq₀.le
    rw [mul_inv_cancel₀ hCq₀.ne'] at h'
    nlinarith only [hh, h']
  refine ⟨hqL, hn, fun ϑ hϑ ↦ ?_⟩
  have hϑ₀ := (mul_pos (zero_lt_one.trans_le hC) hγ).trans_le hϑ.1
  have hhq : 1 ≤ 2 * (Cq * γ) * q := by
    rw [mul_comm _ q, ← div_le_iff₀ (show 0 < 2 * (Cq * γ) by positivity), one_div]
    exact hlo
  have hdens : 2 / q ≤ ϑ / 4 := by
    apply (div_le_iff₀ hq).2
    have h₁ := mul_le_mul_of_nonneg_right hC₁ (show 0 ≤ γ * q by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hϑ.1 hq.le
    nlinarith only [hhq, h₁, h₂]
  have hroot : (ϑ / 8) ^ (-1 / q) ≤ 2 := by
    have hqθ : q⁻¹ ≤ ϑ / 8 := by
      rw [div_eq_mul_inv] at hdens
      linarith only [hdens, hϑ₀]
    have h := Real.rpow_le_rpow_of_nonpos (inv_pos.2 hq) hqθ (neg_nonpos.2 (inv_pos.2 hq).le)
    rw [Real.inv_rpow hq.le, ← Real.rpow_neg hq.le, neg_neg] at h
    simpa only [neg_div, one_div] using h.trans (count_rpow_inv_le_two hq)
  have hKr : Cstar ^ (1 / q) ≤ K :=
    (Real.rpow_le_rpow Cstar_pos.le (le_max_right 1 Cstar) (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hK (show 1 / q ≤ 1 by
        rw [div_le_iff₀ hq, one_mul]
        exact hL.trans hqL)).trans_eq (Real.rpow_one K))
  have hD : D / t ≤ Cq := le_max_right ..
  have hDt : D * Cq⁻¹ ≤ t := by
    rw [← div_eq_mul_inv, div_le_iff₀ hCq₀]
    exact ((div_le_iff₀ ht).1 hD).trans_eq (mul_comm ..)
  refine ⟨hdens, ?_, ?_⟩
  · change 9 * s⁻¹ * Cstar ^ (1 / q) * (ϑ / 8) ^ (-1 / q) * (A * q * γ) ≤ t
    have hqγ' : A * q * γ ≤ A * Cq⁻¹ := (mul_assoc A q γ).le.trans
      (mul_le_mul_of_nonneg_left hqγ hA.le)
    calc
      _ ≤ 9 * s⁻¹ * K * 2 * (A * Cq⁻¹) := by gcongr
      _ = D * Cq⁻¹ := by dsimp only [D]; ring
      _ ≤ _ := hDt
  · change ϑ / (C * γ) ≤ s * q * ϑ / 96
    have hc : 192 * Cq ≤ C * s := (div_le_iff₀ hs).1 hC₂
    have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ γ * q by positivity)
    rw [div_le_iff₀ (mul_pos (zero_lt_one.trans_le hC) hγ)]
    have hprod : 96 ≤ s * q * (C * γ) := by nlinarith only [h, hhq]
    have hp := mul_le_mul_of_nonneg_right hprod hϑ₀.le
    calc
      ϑ = (96 * ϑ) / 96 := by ring
      _ ≤ (s * q * (C * γ) * ϑ) / 96 := div_le_div_of_nonneg_right hp (by norm_num)
      _ = _ := by ring

end AnomalousScaling
