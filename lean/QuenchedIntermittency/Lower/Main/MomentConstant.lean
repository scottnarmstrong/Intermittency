module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.molecularRatio
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The numerical constants of the conclusion of Theorem 3.1

`05-lower.tex:42`: the molecular ratio decreases with the scale, and the retained-cell bound
`(c₁ η σ̄ₘ/σ̄ₗ)^{p/2}` dominates `c^p η^{p/2} 3^{γ (p/2) (m-l)}`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace QuenchedIntermittency

/-- With `c₂ = c₁/(2 √(1 + C_mol))`, the bound `ρ ≥ (2 √(1+C_mol))⁻¹ 3^{γ(L-2)}` on the diffusivity ratio gives
`c^p η^{p/2} 3^{γ(p/2)L} ≤ 4/5 (cw/2)^p (c₁ η ρ)^{p/2}` for `c ≤ (4/5)(cw/2)√c₂/3`. -/
theorem qilowC_moment_constant {p γ η L cw c₁ ρ Cmol c : ℝ} (hp : 2 ≤ p) (hγ1 : γ ≤ 1)
    (hη : 0 ≤ η) (hcw : 0 ≤ cw) (hc₁ : 0 < c₁) (hCmol : 0 ≤ Cmol)
    (hρ : 1 / (2 * Real.sqrt (1 + Cmol)) * (3 : ℝ) ^ (γ * (L - 2)) ≤ ρ) (hc0 : 0 ≤ c)
    (hcle : c ≤ 4 / 5 * (cw / 2) * Real.sqrt (c₁ / (2 * Real.sqrt (1 + Cmol))) / 3) :
    c ^ p * η ^ (p / 2) * (3 : ℝ) ^ (γ * (p / 2) * L) ≤
      4 / 5 * (cw / 2) ^ p * (c₁ * η * ρ) ^ (p / 2) := by
  have hs : 0 < Real.sqrt (1 + Cmol) := Real.sqrt_pos.2 (by linarith only [hCmol])
  set c₂ := c₁ / (2 * Real.sqrt (1 + Cmol)) with hc₂def
  have hc₂ : 0 < c₂ := by positivity
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hρ' : η * (c₂ * (3 : ℝ) ^ (γ * (L - 2))) ≤ c₁ * η * ρ := by
    have h := mul_le_mul_of_nonneg_left hρ (mul_nonneg hc₁.le hη)
    calc _ = c₁ * η * (1 / (2 * Real.sqrt (1 + Cmol)) * (3 : ℝ) ^ (γ * (L - 2))) := by
          rw [hc₂def]; field_simp
      _ ≤ _ := h
  have hA : η ^ (p / 2) * c₂ ^ (p / 2) * (3 : ℝ) ^ (γ * (L - 2) * (p / 2)) ≤ (c₁ * η * ρ) ^ (p / 2) := by
    calc _ = (η * (c₂ * (3 : ℝ) ^ (γ * (L - 2)))) ^ (p / 2) := by
          rw [Real.mul_rpow hη (by positivity), Real.mul_rpow hc₂.le (by positivity),
            ← Real.rpow_mul (by norm_num), mul_assoc]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hρ' (by positivity)
  have hB : (3 : ℝ) ^ (-p) * (3 : ℝ) ^ (γ * (p / 2) * L) ≤ (3 : ℝ) ^ (γ * (L - 2) * (p / 2)) := by
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith only [mul_le_mul_of_nonneg_right hγ1 hp0]
  have hC : c ^ p ≤ 4 / 5 * (cw / 2) ^ p * c₂ ^ (p / 2) * (3 : ℝ) ^ (-p) := by
    have h1 : c ^ p ≤ (4 / 5 * (cw / 2) * Real.sqrt c₂ / 3) ^ p :=
      Real.rpow_le_rpow hc0 hcle (by positivity)
    have h45 : (4 / 5 : ℝ) ^ p ≤ 4 / 5 := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)
        (show (1 : ℝ) ≤ p by linarith only [hp])
    have e : (4 / 5 * (cw / 2) * Real.sqrt c₂ / 3) ^ p =
        (4 / 5 : ℝ) ^ p * (cw / 2) ^ p * c₂ ^ (p / 2) * (3 : ℝ) ^ (-p) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hc₂.le, Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num)]
      congr 3
      ring
    rw [e] at h1
    refine h1.trans ?_
    gcongr
  calc c ^ p * η ^ (p / 2) * (3 : ℝ) ^ (γ * (p / 2) * L)
      ≤ (4 / 5 * (cw / 2) ^ p * c₂ ^ (p / 2) * (3 : ℝ) ^ (-p)) * η ^ (p / 2) *
        (3 : ℝ) ^ (γ * (p / 2) * L) := by gcongr
    _ = 4 / 5 * (cw / 2) ^ p * (η ^ (p / 2) * c₂ ^ (p / 2) *
        ((3 : ℝ) ^ (-p) * (3 : ℝ) ^ (γ * (p / 2) * L))) := by ring
    _ ≤ 4 / 5 * (cw / 2) ^ p * (η ^ (p / 2) * c₂ ^ (p / 2) *
        (3 : ℝ) ^ (γ * (L - 2) * (p / 2))) := by gcongr
    _ ≤ _ := by gcongr

end QuenchedIntermittency
