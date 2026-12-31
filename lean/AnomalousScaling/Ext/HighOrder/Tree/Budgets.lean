module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Weighted.Defs.ShellSums
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Root.Threshold.Rare
import Mathlib.Tactic.FieldSimp

/-!
# Smallness of the tree estimate at high orders

At the orders `p` with `√(pγ) ≤ γ ^ β`, `β > 0`, the product `p γ h³` tends to zero with `γ`. This is
the one condition from which the budgets of the weighted tree of AZ §8 follow (for the counts, the
transfer, the bottom windows and the shell weights). The pressure range is the case `β = 1 / 4`.
-/

public section

namespace AnomalousScaling.Weighted

/-- The pressure range lies in the range of orders with `β = 1 / 4`. -/
theorem rarePower_of_pressureRange {κ c γ₀ γ p : ℝ} (hκ : 2 / 3 < κ) (hc : c ≤ 1)
    (hγ₀ : γ₀ ≤ 1 / 256) (hr : (γ, p) ∈ pressureRange κ c γ₀) :
    γ ∈ Set.Ioc 0 γ₀ ∧ 1 ≤ p ∧ Real.sqrt (p * γ) ≤ γ ^ (1 / 4 : ℝ) :=
  ⟨⟨hr.1, hr.2.1⟩, hr.2.2.1, Root.sqrt_mul_le_quarter_power_of_range hκ hr.1 (hr.2.1.trans hγ₀)
    (zero_le_one.trans hr.2.2.1) hc hr.2.2.2 (Int.toNat_of_nonneg
      (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ]) (abs_nonneg _))))⟩

/-- A threshold for the orders with `√(pγ) ≤ γ ^ (1 / 4)` is a threshold for the pressure range at
every constant `c ≤ 1`. -/
theorem exists_pressureRange_of_rarePower {κ : ℝ} (hκ : 2 / 3 < κ) {P : ℝ → ℝ → Prop}
    (H : ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p →
      Real.sqrt (p * γ) ≤ γ ^ (1 / 4 : ℝ) → P γ p) :
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ → P γ p := by
  obtain ⟨γ₀, hg, H⟩ := H
  refine ⟨1, ⟨one_pos, le_rfl⟩, fun c hc ↦ ⟨γ₀, hg, fun hr ↦ ?_⟩⟩
  obtain ⟨hγ, hp, hpow⟩ := rarePower_of_pressureRange hκ hc.2 hg.2 hr
  exact H hγ hp hpow

/-- At the orders with `√(pγ) ≤ γ ^ β`, the quantity `p γ h³` is below any prescribed `u > 0`, and
so are `pγ` and `p γ h²`. -/
theorem exists_rarePower_budget_threshold {κ β u : ℝ} (hκ : 2 / 3 < κ) (hβ : 0 < β) (hu : 0 < u) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 0 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
        p * γ ≤ u ∧ p * (γ * (h : ℝ) ^ 2) ≤ u ∧ p * (γ * (h : ℝ) ^ 3) ≤ u := by
  obtain ⟨γ₀, hγ₀, hγ₀', H⟩ :=
    Range.exists_block_length_threshold hκ 1 (mul_pos two_pos hβ) 3 hu
  refine ⟨γ₀, ⟨hγ₀, hγ₀'⟩, ?_⟩
  intro γ p hγ hp hpow h hh
  obtain ⟨hh₁, hsmall⟩ := H γ hγ.1 hγ.2 h hh
  have hγp := Real.rpow_nonneg hγ.1.le β
  have hpγ : p * γ ≤ γ ^ (2 * β) := by
    rw [mul_comm 2 β, Real.rpow_mul hγ.1.le, Real.rpow_two]
    exact (Real.sqrt_le_left hγp).1 hpow
  have h₃ : p * (γ * (h : ℝ) ^ 3) ≤ u := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hpγ (by positivity)).trans
      (by simpa only [Real.rpow_ofNat] using hsmall)
  have hpγ₀ : 0 ≤ p * γ := mul_nonneg hp hγ.1.le
  refine ⟨(le_mul_of_one_le_right hpγ₀ (one_le_pow₀ hh₁)).trans ((mul_assoc _ _ _).trans_le h₃),
    le_trans ?_ h₃, h₃⟩
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh₁ (by norm_num)) hpγ₀

/-- The threshold `θ₁` pays for a multiple of `p h` when `p γ h³` is small. -/
theorem mul_height_le_thetaOne_sq {R csg cT cstar γ p : ℝ} {h : ℕ} (hR : 0 < R)
    (hcstar : 0 ≤ cstar) (hγ : 0 < γ) (hh : 0 < h)
    (hp : p * (γ * (h : ℝ) ^ 3) ≤ csg * (cT ^ 2 * cstar) / R) :
    R * (p * h) ≤ csg * thetaOne cT cstar γ h ^ 2 := by
  have hθ : thetaOne cT cstar γ h ^ 2 * (γ * (h : ℝ) ^ 2) = cT ^ 2 * cstar := by
    unfold thetaOne
    simp only [mul_pow, inv_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt hcstar]
    field_simp
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < γ * (h : ℝ) ^ 2)
  rw [mul_assoc csg, hθ]
  exact (by ring : _ = R * (p * (γ * (h : ℝ) ^ 3))).trans_le ((le_div_iff₀' hR).1 hp)

end AnomalousScaling.Weighted
