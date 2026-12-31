module

public import QuenchedIntermittency.Window.Lower.Main.Tails
public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Common.Range.Arithmetic
import QuenchedIntermittency.Window.Descent.Errors.Main

/-! # The good event of a local comparison

The four tests at a localization point control descent, local homogenization, the
cutoff band and the regularity count. The latter two use the observation window
of the drift estimate in `Forcing`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.Window

variable {d : ℕ}

/-- The event `L_v` for the local comparison, using the count and shell sum of the
comparison window. The full-window homogenization event is common to all points. -/
@[expose] noncomputable def qiwinlowB_localGood [NeZero d] (M : ABKModel d)
    (γ ε ε₀ δcnt CX : ℝ) (h : ℕ) (l : ℤ) (V : Window d) : Set (ℤ → ShellField d) :=
  {ω | (∑ r ∈ Finset.Icc V.scale (l - 1), pathError M.nu (sigmaBar M) ∅ 1 ω V.centre r l) ≤ ε ∧
    homogErrorS (1 / 16) 1 V.centre V.scale (coeffField M.nu V.scale ω) (sigmaBar M V.scale) ≤ ε ∧
    windowShellSum γ l V ω ≤ γ ^ (-3 / 8 : ℝ) ∧
    windowCount M.nu (sigmaBar M) δcnt ε₀ h ∅ V l ω ≤ ENNReal.ofReal (|Real.log γ| / (16 * CX))}

/-- The four failure probabilities in the local comparison sum to a uniform
exponential bound at speed `h * p`. -/
theorem qiwinlowB_localGood_tail_of_one_le (d : ℕ) (hd : 2 ≤ d) {cstar κ C₆ ε ε₀ δcnt CX : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hC₆ : 1 ≤ C₆) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hδcnt : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c K γ₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ {cflat p : ℝ}, 0 < cflat → cflat ≤ 1 → 1 ≤ p →
    p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ (l : ℤ) (V : Window d), V.rot = 1 →
    V.scale = l - max 2 ⌈C₆ * p / blockLength κ γ⌉ * blockLength κ γ →
    M.P.toMeasure (qiwinlowB_localGood M γ ε ε₀ δcnt CX (blockLength κ γ).toNat l V)ᶜ ≤
      ENNReal.ofReal (K * Real.exp (-(c * blockLength κ γ * p))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨c₁, K₁, γ₁, hc₁, hK₁, hγ₁, H₁⟩ := qidesA_prob_sum_pathError_gt_of_one_le d hd cstar hcstar κ hκ C₆ ε hC₆ hε
  obtain ⟨γ₂, hγ₂, H₂⟩ := qiwinlowB_error_tail d hcstar.1 hε
  obtain ⟨c₃, hc₃, H₃⟩ := qiwinlowB_shell_tail d
  obtain ⟨γ₄, K₄, c₄, hγ₄, hK₄, hc₄, H₄⟩ := qiwinlowB_count_tail d hd hcstar.1 hε₀ hδcnt
  obtain ⟨δ, hδ, hδ₁, Hδ⟩ := Range.exists_block_length_threshold hκ.1 1 (by norm_num : 0 < (1 / 2 : ℝ)) 1 zero_lt_one
  let c := min c₁ (min (Real.log 2) (min c₃ c₄))
  refine ⟨c, K₁ + 1 + 2 + K₄, min γ₁ (min γ₂ (min γ₄ (min δ (Real.exp (-(16 * CX)))))),
    lt_min hc₁ (lt_min (Real.log_pos (by norm_num)) (lt_min hc₃ hc₄)), by positivity,
    lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₄ (lt_min hδ (Real.exp_pos _)))), ?_⟩
  intro γ hγ hsmall M hM hR cflat p hcf0 hcf1 hp hpmax l V hV hscale
  simp only [le_min_iff] at hsmall
  let h := blockLength κ γ
  have hhcast : (h.toNat : ℤ) = h := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hhreal : (h.toNat : ℝ) = (h : ℝ) := by exact_mod_cast hhcast
  obtain ⟨hh, hγh⟩ := Hδ γ hγ hsmall.2.2.2.1 h.toNat hhcast
  rw [hhreal, Real.rpow_one] at hγh
  have hh0 : (0 : ℝ) < h := zero_lt_one.trans_le (hhreal ▸ hh)
  have hγ1 : γ ≤ 1 := (hsmall.2.2.2.1.trans hδ₁).trans (by norm_num)
  let q := γ ^ (-3 / 4 : ℝ)
  have hq : (h : ℝ) * p ≤ q := by
    have hh' : (h : ℝ) ≤ γ ^ (-1 / 2 : ℝ) := by
      rw [neg_div, Real.rpow_neg hγ.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hγ _), mul_comm]
      exact hγh
    have hp' : p ≤ (γ * h) ^ (-1 / 2 : ℝ) := by
      rw [neg_div]
      exact hpmax.trans (mul_le_of_le_one_left (Real.rpow_nonneg (mul_nonneg hγ.le hh0.le) _) hcf1)
    have hpow : (h : ℝ) * (h : ℝ) ^ (-1 / 2 : ℝ) = (h : ℝ) ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (h : ℝ)]
      rw [← Real.rpow_add hh0]
      norm_num
    calc
      _ ≤ h * (γ * h) ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hp' hh0.le
      _ = γ ^ (-1 / 2 : ℝ) * (h : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow hγ.le hh0.le, ← mul_left_comm, hpow]
      _ ≤ γ ^ (-1 / 2 : ℝ) * (γ ^ (-1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh0.le hh' (by norm_num)) (by positivity)
      _ = q := by
        rw [← Real.rpow_mul hγ.le, ← Real.rpow_add hγ]
        norm_num [q]
  have hdecay {b r : ℝ} (hb : c ≤ b) (hbr : 0 ≤ b) (hr : (h : ℝ) * p ≤ r) :
      Real.exp (-(b * r)) ≤ Real.exp (-(c * h * p)) := by
    rw [mul_assoc c]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul hb hr (by positivity) hbr))
  have h₁ := H₁ cflat hcf0 hcf1 γ hγ hsmall.1 M hM hR p hp hpmax l V.centre
  have hstart : l - (max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2) + 2 = V.scale := by
    rw [hscale]
    ring
  dsimp only at h₁
  rw [hstart] at h₁
  have h₂ := (H₂ γ hγ hsmall.2.1 M hM hR V.centre V.scale).trans
    (ENNReal.ofReal_le_ofReal (hdecay ((min_le_right _ _).trans (min_le_left _ _))
      (Real.log_nonneg (by norm_num)) hq))
  have h₃ := (by simpa only [hM.1] using H₃ M V l :
      M.P.toMeasure {ω | γ ^ (-3 / 8 : ℝ) < windowShellSum γ l V ω} ≤
        ENNReal.ofReal (2 * Real.exp (-(c₃ * q)))).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hdecay ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hc₃.le hq) (by norm_num)))
  let t := |Real.log γ| / (16 * CX)
  have ht : 1 ≤ t := by
    dsimp only [t]
    rw [le_div_iff₀ (show 0 < 16 * CX by positivity), one_mul]
    simpa only [neg_neg] using
      (neg_le_neg ((Real.log_le_iff_le_exp hγ).2 hsmall.2.2.2.2)).trans (neg_le_abs _)
  have hl : V.scale ≤ l := by
    rw [hscale]
    exact sub_le_self _ (mul_nonneg (zero_le_two.trans (le_max_left _ _)) (by exact_mod_cast hh0.le))
  have hqt : q ≤ t / γ := calc
    _ ≤ γ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by norm_num)
    _ = 1 / γ := by rw [Real.rpow_neg_one, one_div]
    _ ≤ _ := div_le_div_of_nonneg_right ht hγ.le
  have hexp₄ : Real.exp (-(c₄ * t / γ)) ≤ Real.exp (-(c * h * p)) := by
    rw [mul_div_assoc]
    exact hdecay ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hc₄.le (hq.trans hqt)
  have h₄ := (H₄ γ hγ hsmall.2.2.1 M hM hR V hV l hl h.toNat t (zero_le_one.trans ht)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp₄ hK₄.le))
  have hexp₁ : Real.exp (-(c₁ * h * p)) ≤ Real.exp (-(c * h * p)) := by
    rw [mul_assoc c₁]
    exact hdecay (min_le_left _ _) hc₁.le le_rfl
  have hd₁ := h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp₁ hK₁.le))
  simp only [qiwinlowB_localGood, Set.compl_ofPred, not_and_or, not_le, Set.ofPred_or,
    ← Set.union_assoc]
  refine ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hd₁ h₂)) h₃)) h₄)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The four failure probabilities in the local comparison sum to a uniform
exponential bound at speed `h * p`. -/
theorem qiwinlowB_localGood_tail (d : ℕ) (hd : 2 ≤ d) {cstar κ C₆ ε ε₀ δcnt CX : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hC₆ : 1 ≤ C₆) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hδcnt : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c K γ₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ {cflat p : ℝ}, 0 < cflat → cflat ≤ 1 → 2 ≤ p →
    p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ (l : ℤ) (V : Window d), V.rot = 1 →
    V.scale = l - max 2 ⌈C₆ * p / blockLength κ γ⌉ * blockLength κ γ →
    M.P.toMeasure (qiwinlowB_localGood M γ ε ε₀ δcnt CX (blockLength κ γ).toNat l V)ᶜ ≤
      ENNReal.ofReal (K * Real.exp (-(c * blockLength κ γ * p))) := by
  obtain ⟨c, K, γ₀, hc, hK, hγ₀, H⟩ :=
    qiwinlowB_localGood_tail_of_one_le d hd hcstar hκ hC₆ hε hε₀ hδcnt hCX
  refine ⟨c, K, γ₀, hc, hK, hγ₀, ?_⟩
  intro γ hγ hsmall M hM hR cflat p hcf0 hcf1 hp hpmax
  exact H γ hγ hsmall M hM hR hcf0 hcf1 (one_le_two.trans hp) hpmax

end QuenchedIntermittency.Window
