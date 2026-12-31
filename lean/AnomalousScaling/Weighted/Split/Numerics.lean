module

public import AnomalousScaling.Weighted.Split.Rare
import AnomalousScaling.Common.Range.Arithmetic

/-! # Smallness in the splitting estimates

The high-degree terms absorb the cap by (Q4). The window gap makes the
ordinary retained-error and count branches small (AZ 08:497–507).
-/

public section

open AnomalousScaling.Root

namespace AnomalousScaling.Weighted

/-- The gap gives simultaneous smallness of the two ordinary branch costs, of the capped
high-degree cost, and of the final sum after dividing by the worst-case weight bound. -/
theorem exists_split_numerics (d D N aStar : ℕ) {κ s₀ CX δcnt Cfr Estar : ℝ}
    (hκ : 2 / 3 < κ) (hs₀ : 0 < s₀) (hCX : 1 ≤ CX) (hδcnt : 0 < δcnt) (hCfr : 1 ≤ Cfr)
    (hcap : splitRareExponent d CX aStar ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3) :
    ∃ C b γ₀ : ℝ, 0 < C ∧ 0 < b ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      let δ := Cfr * (3 : ℝ) ^ (-s₀ * (h : ℝ))
      let ε := 4 * Real.exp ((aStar : ℝ) * CX) * Real.exp (-CX * δcnt * h)
      let cap := Real.exp (splitRareExponent d CX aStar * h)
      let ς := (2 * (2 : ℝ) ^ D) * (δ + ε + ((h : ℝ) + 1) * γ ^ 9)
      δ ≤ 1 ∧ ε ≤ 1 ∧ cap * δ ^ N ≤ γ ^ 10 ∧ ς ≤ C * γ ^ b ∧
        rhoC d + 3 ≤ (3 : ℝ) ^ h := by
  let B := 4 * Real.exp ((aStar : ℝ) * CX)
  let b := min (κ * s₀) (min (κ * CX * δcnt / Real.log 3) 1)
  have hκ₀ : 0 < κ := by linarith only [hκ]
  have hCX₀ : 0 < CX := zero_lt_one.trans_le hCX
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hCfr₀ : 0 < Cfr := zero_lt_one.trans_le hCfr
  have hB : 0 < B := by positivity
  have hb : 0 < b := lt_min (mul_pos hκ₀ hs₀) (lt_min (by positivity) one_pos)
  let η := min 1 (min Cfr⁻¹ (min B⁻¹ (Cfr ^ N)⁻¹))
  have hη : 0 < η := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨γ₀, hγ₀, hγ₀', hthreshold⟩ :=
    Range.exists_block_length_threshold hκ (max 1 (rhoC d + 3)) hb 1 hη
  refine ⟨(2 * (2 : ℝ) ^ D) * (Cfr + B + 2), b, γ₀, by positivity, hb, ⟨hγ₀, hγ₀'⟩, ?_⟩
  intro γ hγ hγ₀h h hh δ ε cap ς
  have hγ₁ : γ ≤ 1 := hγ₀h.trans (hγ₀'.trans (by norm_num))
  obtain ⟨hlarge, hsmall⟩ := hthreshold γ hγ hγ₀h h hh
  rw [Real.rpow_one] at hsmall
  have hh₁ : 1 ≤ (h : ℝ) := (le_max_left ..).trans hlarge
  have hγb : γ ^ b ≤ η := (le_mul_of_one_le_right (Real.rpow_nonneg hγ.le _) hh₁).trans hsmall
  have h3 := Range.three_rpow_neg_block_length_le hγ hγ₁ hh
  have hpow (x : ℝ) (hx : 0 ≤ x) : (3 : ℝ) ^ (-x * (h : ℝ)) ≤ γ ^ (κ * x) := by
    have H := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h3 hx
    rw [← Real.rpow_mul three_pos.le, ← Real.rpow_mul hγ.le] at H
    simpa only [neg_mul, mul_comm x (h : ℝ)] using H
  have hδ : δ ≤ Cfr * γ ^ b := by
    exact mul_le_mul_of_nonneg_left ((hpow s₀ hs₀.le).trans
      (Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ (min_le_left ..))) hCfr₀.le
  have hε : ε ≤ B * γ ^ b := by
    dsimp only [ε]
    change B * _ ≤ _
    have hCXδ : 0 ≤ CX * δcnt := mul_nonneg hCX₀.le hδcnt.le
    have Hex : Real.exp (-CX * δcnt * h) = (3 : ℝ) ^ (-(CX * δcnt / Real.log 3) * h) := by
      rw [Real.rpow_def_of_pos three_pos]
      congr 1
      field_simp
    rw [Hex]
    have H := hpow (CX * δcnt / Real.log 3) (div_nonneg hCXδ hlog.le)
    have hxe : κ * (CX * δcnt / Real.log 3) = κ * CX * δcnt / Real.log 3 := by ring
    rw [hxe] at H
    exact mul_le_mul_of_nonneg_left (H.trans
      (Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ ((min_le_right ..).trans (min_le_left ..)))) hB.le
  have hcap' : cap * δ ^ N ≤ Cfr ^ N * γ ^ (20 : ℝ) := by
    let x := 20 / κ
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have he : splitRareExponent d CX aStar + x * Real.log 3 ≤ N * s₀ * Real.log 3 := by
      have H := (add_le_add hcap (le_max_right 1 (20 * Real.log 3 / κ))).trans hNs.le
      have hxlog : x * Real.log 3 = 20 * Real.log 3 / κ := by dsimp [x]; ring
      simpa only [← hxlog] using H
    have hce : Real.exp ((splitRareExponent d CX aStar - N * s₀ * Real.log 3) * h) ≤
        (3 : ℝ) ^ (-x * (h : ℝ)) := by
      rw [Real.rpow_def_of_pos three_pos, Real.exp_le_exp]
      have H := mul_le_mul_of_nonneg_right
        (show splitRareExponent d CX aStar - N * s₀ * Real.log 3 ≤ -x * Real.log 3 by linarith only [he])
        (Nat.cast_nonneg (α := ℝ) h)
      exact H.trans_eq (by ring)
    have hxκ : κ * x = 20 := by dsimp [x]; field_simp
    calc
      _ = Cfr ^ N * Real.exp ((splitRareExponent d CX aStar - N * s₀ * Real.log 3) * h) := by
        dsimp only [cap, δ]
        rw [mul_pow, Real.rpow_def_of_pos three_pos, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Cfr ^ N * (3 : ℝ) ^ (-x * (h : ℝ)) := mul_le_mul_of_nonneg_left hce (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hpow x hx).trans_eq (by rw [hxκ])) (by positivity)
  have hbb : b ≤ 1 := (min_le_right ..).trans (min_le_right ..)
  have hγe : γ ≤ γ ^ b := (by rw [Real.rpow_one] : γ = γ ^ (1 : ℝ)).le.trans
    (Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ hbb)
  have hγh : γ * h ≤ 1 :=
    (mul_le_mul_of_nonneg_right hγe (Nat.cast_nonneg _)).trans (hsmall.trans (min_le_left ..))
  have hγpow : γ ^ 10 ≤ γ ^ b := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ (hbb.trans (by norm_num))
  have hηCfr : η ≤ Cfr⁻¹ := (min_le_right ..).trans (min_le_left ..)
  have hηB : η ≤ B⁻¹ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hηN : η ≤ (Cfr ^ N)⁻¹ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  have hscale : Cfr ^ N * γ ^ 10 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hγpow.trans (hγb.trans hηN)) (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  refine ⟨hδ.trans ((mul_le_mul_of_nonneg_left (hγb.trans hηCfr)
    hCfr₀.le).trans_eq (mul_inv_cancel₀ hCfr₀.ne')),
    hε.trans ((mul_le_mul_of_nonneg_left (hγb.trans hηB)
      hB.le).trans_eq (mul_inv_cancel₀ hB.ne')), ?_, ?_, ?_⟩
  · refine hcap'.trans ?_
    rw [Real.rpow_ofNat, show (20 : ℕ) = 10 + 10 by decide, pow_add, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hscale (by positivity)).trans_eq (one_mul _)
  · have hhγ : ((h : ℝ) + 1) * γ ^ 9 ≤ 2 * γ ^ b := by
      have H : ((h : ℝ) + 1) * γ ≤ 2 := by rw [add_mul, mul_comm (h : ℝ), one_mul]; linarith only [hγh, hγ₁]
      rw [pow_succ γ 8, mul_comm (γ ^ 8), ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right H (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [← Real.rpow_ofNat]
      exact Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ (hbb.trans (by norm_num))
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hδ hε) hhγ) (by positivity)).trans_eq
      (by ring)
  · exact ((le_max_right ..).trans hlarge).trans (by exact_mod_cast
      (Nat.lt_pow_self (n := h) (by norm_num : 1 < 3)).le)

end AnomalousScaling.Weighted
