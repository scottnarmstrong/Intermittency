module

public import SpontaneousStochasticity.Interfaces.Gain
import SpontaneousStochasticity.Gain.ActiveVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalized variance as a weighted shell count -/

public section

namespace SpontaneousStochasticity.Gain

open Interfaces

/-- Cancel the normalization in the explicit variance and bound the relative
shell weights as in sections/04-fixed-cutoff.tex:829–831. -/
theorem comparison_variance_ratio {gamma cstar c1 σ ε : ℝ} {m h h0 : ℤ}
    (hg : 0 < gamma) (hcstar : 0 < cstar) (hc1 : 0 < c1) (hσ : 0 < σ)
    (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (hh0 : 0 ≤ h0) (hh : h0 ≤ h)
    (hN₁ : (9 / 16 : ℝ) * c1 * (Real.sqrt gamma)⁻¹ ≤ ((h - h0 : ℤ) : ℝ))
    (hN₂ : ((h - h0 : ℤ) : ℝ) ≤ c1 * (Real.sqrt gamma)⁻¹)
    (hlo : (1 + ε)⁻¹ ^ 2 ≤ σ ^ 2 /
      (cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (m : ℝ))))
    (hhi : σ ^ 2 / (cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (m : ℝ))) ≤
      (17 / 16) * (1 - ε)⁻¹ ^ 2) :
    let b := (3 : ℝ) ^ (2 * gamma * (h : ℝ))
    let Q := Compare.comparisonVariance gamma cstar σ m h h0 / (c1 * Real.log 3 * Real.sqrt gamma)
    (9 / 17) * (1 - ε) ^ 2 ≤ Q ∧ Q ≤ b * (1 + ε) ^ 2 := by
  let a := (3 : ℝ) ^ (2 * gamma * (m : ℝ))
  let b := (3 : ℝ) ^ (2 * gamma * (h : ℝ))
  let Z := cstar * gamma⁻¹ * a
  let X := c1 * (Real.sqrt gamma)⁻¹
  let N := ((h - h0 : ℤ) : ℝ)
  let S := ∑ k ∈ Finset.Ioc (m + h0) (m + h), (3 : ℝ) ^ (2 * gamma * (k : ℝ))
  have hsqrt := Real.sqrt_pos.2 hg
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hZ : 0 < Z := mul_pos (mul_pos hcstar (inv_pos.mpr hg)) ha
  have hX : 0 < X := mul_pos hc1 (inv_pos.mpr hsqrt)
  have he₁ : 0 < 1 + ε := by linarith only [hε₀]
  have he₂ : 0 < 1 - ε := sub_pos.mpr hε
  obtain ⟨hl, hu⟩ := comparison_upper_shell_weight_bounds hg m h h0 hh0 hh
  change N * a ≤ S at hl
  change S ≤ N * (a * b) at hu
  have hwl : (9 / 16 : ℝ) ≤ S / (a * X) := by
    apply (le_div_iff₀ (mul_pos ha hX)).2
    calc
      _ = ((9 / 16 : ℝ) * c1 * (Real.sqrt gamma)⁻¹) * a := by dsimp [X]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hN₁ ha.le).trans hl
  have hwu : S / (a * X) ≤ b := by
    apply (div_le_iff₀ (mul_pos ha hX)).2
    calc
      S ≤ N * (a * b) := hu
      _ ≤ X * (a * b) := mul_le_mul_of_nonneg_right hN₂ (mul_nonneg ha.le hb.le)
      _ = _ := by ring
  change (1 + ε)⁻¹ ^ 2 ≤ σ ^ 2 / Z at hlo
  change σ ^ 2 / Z ≤ (17 / 16) * (1 - ε)⁻¹ ^ 2 at hhi
  have hzl : (16 / 17 : ℝ) * (1 - ε) ^ 2 ≤ Z / σ ^ 2 := by
    have hu := (div_le_iff₀ hZ).mp hhi
    rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div,
      le_div_iff₀ (sq_pos_of_pos he₂)] at hu
    apply (le_div_iff₀ (sq_pos_of_pos hσ)).2
    linarith only [hu]
  have hzu : Z / σ ^ 2 ≤ (1 + ε) ^ 2 := by
    have hl := (le_div_iff₀ hZ).mp hlo
    rw [inv_pow, mul_comm _ Z, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos he₁)] at hl
    exact (div_le_iff₀ (sq_pos_of_pos hσ)).2 (by simpa only [mul_comm] using hl)
  have hμ : Compare.comparisonVariance gamma cstar σ m h h0 / (c1 * Real.log 3 * Real.sqrt gamma) =
      S / (a * X) * (Z / σ ^ 2) := by
    have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hγ : gamma⁻¹ = (Real.sqrt gamma)⁻¹ ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hg.le]
    rw [Compare.comparisonVariance]
    change cstar * Real.log 3 * σ⁻¹ ^ 2 * S / (c1 * Real.log 3 * Real.sqrt gamma) = _
    dsimp only [Z, X]
    rw [hγ]
    field_simp [hlog.ne', ha.ne', hc1.ne', hsqrt.ne', hσ.ne']
  dsimp only
  rw [hμ]
  constructor
  · have hmul := mul_le_mul hwl hzl (by positivity : 0 ≤ (16 / 17 : ℝ) * (1 - ε) ^ 2)
      ((by norm_num : (0 : ℝ) ≤ 9 / 16).trans hwl)
    linarith only [hmul]
  · exact mul_le_mul hwu hzu (by positivity) hb.le

end SpontaneousStochasticity.Gain
