module

public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Root.Threshold.Rare

/-!
# Small parameters for the leaf estimate

The finite collection of small bounds used in AZ 08:694–696.
-/

public section

namespace AnomalousScaling.Weighted

open AnomalousScaling.Range

/-- At sufficiently small disorder, the decaying terms in the leaf weight satisfy any prescribed
positive tolerances at every order with `√(pγ) ≤ γ ^ β`. -/
theorem exists_leaf_range_threshold_of_rarePower {κ β : ℝ} (hκ : 2 / 3 < κ) (hβ : 0 < β)
    (H CX Cex : ℝ) (hCX : 0 < CX) (hCex : 0 < Cex)
    {ε τ η : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hη : 0 < η) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → Real.sqrt (p * γ) ≤ γ ^ β →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
        1 ≤ (h : ℝ) ∧ H ≤ (h : ℝ) ∧ (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 ∧
        Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹) ≤ ε ∧
        Real.sqrt (4 * p * γ) ≤ τ ∧
        ((h : ℝ) + 1) * γ ^ (10 : ℕ) ≤ ε / 2 ∧ CX * γ ≤ η := by
  let L := max 1 (max H (max (2 * Cex / ε) (-4 * Real.logb 3 (ε / (2 * Cex)))))
  let δ := min (Real.logb 3 2) (min (τ / 2) (min (ε / 4) (η / CX)))
  have hlog : 0 < Real.logb 3 2 := Real.logb_pos (by norm_num) (by norm_num)
  have hδ : 0 < δ := lt_min hlog (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨γ₀, hg₀, hg₁, hsmall⟩ :=
    exists_block_length_threshold hκ L (a := min β 1) (lt_min hβ one_pos) 1 hδ
  refine ⟨γ₀, ⟨hg₀, hg₁⟩, ?_⟩
  intro γ p hr hpow h hh
  have hγ := hr.1
  have hγ1 : γ ≤ 1 := hr.2.trans (hg₁.trans (by norm_num))
  obtain ⟨hL, hsmall⟩ := hsmall γ hγ hr.2 h hh
  rw [Real.rpow_one] at hsmall
  have hh₁ : 1 ≤ (h : ℝ) := (le_max_left ..).trans hL
  have hh₀ : (0 : ℝ) < h := zero_lt_one.trans_le hh₁
  have hγr : γ ≤ γ ^ (min β 1) := by
    calc
      _ = γ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (min_le_right ..)
  have hγh : γ * (h : ℝ) ≤ δ := (mul_le_mul_of_nonneg_right hγr hh₀.le).trans hsmall
  have hq : γ ^ (min β 1) ≤ δ :=
    (le_mul_of_one_le_right (Real.rpow_nonneg hγ.le _) hh₁).trans hsmall
  refine ⟨hh₁, (le_max_left ..).trans ((le_max_right ..).trans hL), ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hγh.trans (min_le_left ..))).trans_eq
      (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num))
  · have hε' : 0 < ε / (2 * Cex) := by positivity
    have hL₁ : 2 * Cex / ε ≤ (h : ℝ) :=
      (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hL))
    have hL₂ : -4 * Real.logb 3 (ε / (2 * Cex)) ≤ (h : ℝ) :=
      (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hL))
    have hinv : (h : ℝ)⁻¹ ≤ ε / (2 * Cex) := by
      have hinvle := inv_anti₀ (by positivity : 0 < 2 * Cex / ε) hL₁
      rwa [inv_div] at hinvle
    have hpow : (3 : ℝ) ^ (-((h : ℝ) / 4)) ≤ ε / (2 * Cex) :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hL₂])).trans_eq
        (Real.rpow_logb (by norm_num) (by norm_num) hε')
    exact (mul_le_mul_of_nonneg_left (add_le_add hpow hinv) hCex.le).trans_eq (by field_simp; ring)
  · rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).1 (hpow.trans
      ((Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (min_le_left ..)).trans
        (hq.trans ((min_le_right ..).trans (min_le_left ..)))))
  · have hle : γ ^ (10 : ℕ) ≤ γ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hγ.le hγ1 (show (1 : ℕ) ≤ 10 by decide)
    calc
      _ ≤ (2 * (h : ℝ)) * γ :=
        mul_le_mul (by linarith only [hh₁]) hle (by positivity) (by positivity)
      _ = 2 * (γ * (h : ℝ)) := by ring
      _ ≤ ε / 2 := by
        have hδ' := hγh.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
        linarith only [hδ']
  · have hηγ := hγr.trans (hq.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
    exact (le_div_iff₀' hCX).1 hηγ

/-- At sufficiently small disorder, the decaying terms in the leaf weight
satisfy any prescribed positive tolerances throughout the range. -/
theorem exists_leaf_range_threshold_of_one_le {κ : ℝ} (hκ : 2 / 3 < κ)
    (H CX Cex : ℝ) (hCX : 0 < CX) (hCex : 0 < Cex)
    {ε β η : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hη : 0 < η) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p c : ℝ}, c ∈ Set.Ioc 0 1 → (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
        1 ≤ (h : ℝ) ∧ H ≤ (h : ℝ) ∧ (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 ∧
        Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹) ≤ ε ∧
        Real.sqrt (4 * p * γ) ≤ β ∧
        ((h : ℝ) + 1) * γ ^ (10 : ℕ) ≤ ε / 2 ∧ CX * γ ≤ η := by
  obtain ⟨γ₀, hg, K⟩ := exists_leaf_range_threshold_of_rarePower (β := 1 / 4) hκ (by norm_num)
    H CX Cex hCX hCex hε hβ hη
  refine ⟨γ₀, hg, fun hc hr _ hh ↦ K ⟨hr.1, hr.2.1⟩ ?_ hh⟩
  exact Root.sqrt_mul_le_quarter_power_of_range hκ hr.1 (hr.2.1.trans hg.2)
    (zero_le_one.trans hr.2.2.1) hc.2 hr.2.2.2 hh

/-- The order-two specialization of the leaf range threshold. -/
theorem exists_leaf_range_threshold {κ : ℝ} (hκ : 2 / 3 < κ)
    (H CX Cex : ℝ) (hCX : 0 < CX) (hCex : 0 < Cex)
    {ε β η : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hη : 0 < η) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p c : ℝ}, c ∈ Set.Ioc 0 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
        1 ≤ (h : ℝ) ∧ H ≤ (h : ℝ) ∧ (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 ∧
        Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹) ≤ ε ∧
        Real.sqrt (4 * p * γ) ≤ β ∧
        ((h : ℝ) + 1) * γ ^ (10 : ℕ) ≤ ε / 2 ∧ CX * γ ≤ η := by
  obtain ⟨γ₀, hg, H⟩ := exists_leaf_range_threshold_of_one_le hκ H CX Cex hCX hCex hε hβ hη
  exact ⟨γ₀, hg, fun hc hr ↦ H hc (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
