module

public import SpontaneousStochasticity.Blocks.Fields
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Scale choices for the local block pairing

The floor in the block width and the Hölder exponent are controlled separately.
The intermediate cell scales and the error tolerance are fixed before the
smallness threshold for the shell exponent is chosen.
-/

public section

namespace SpontaneousStochasticity.LocalBlock

/-- The Hölder normalization across a block of width `⌊c₁ / √γ⌋`
(sections/05-contraction.tex:452). -/
theorem localBlock_holderScaleBound {Creg c1 gamma : ℝ} (hCreg : 0 < Creg)
    (hgamma : 0 < gamma) (hc1 : c1 ≤ min 1 (Real.log 2 / Real.log 3 / Creg)) :
    (3 : ℝ) ^ ((Creg * Real.sqrt gamma) * (Blocks.blockWidth c1 gamma : ℝ)) ≤ 2 := by
  have hs : 0 < Real.sqrt gamma := Real.sqrt_pos.2 hgamma
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hfloor : (Blocks.blockWidth c1 gamma : ℝ) ≤ c1 * (Real.sqrt gamma)⁻¹ :=
    Int.floor_le _
  have hscaled :
      (Creg * Real.sqrt gamma) * (Blocks.blockWidth c1 gamma : ℝ) ≤ Creg * c1 := by
    calc
      _ ≤ (Creg * Real.sqrt gamma) * (c1 * (Real.sqrt gamma)⁻¹) :=
        mul_le_mul_of_nonneg_left hfloor (mul_pos hCreg hs).le
      _ = Creg * c1 := by field_simp
  have htop : Creg * c1 ≤ Real.log 2 / Real.log 3 := by
    rw [mul_comm]
    exact (le_div_iff₀ hCreg).mp (hc1.trans (min_le_right _ _))
  apply (Real.rpow_le_iff_le_log (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 2)).2
  exact (le_div_iff₀ hlog).mp (hscaled.trans htop)

/-- A sufficiently small shell exponent gives any prescribed integer
lower bound on the width of the block. -/
private theorem localBlock_width_ge {c1 gamma : ℝ} {H : ℤ} (hc1 : 0 < c1)
    (hgamma : 0 < gamma) (hH : 0 < H) (hsmall : gamma ≤ (c1 / (H : ℝ)) ^ 2) :
    H ≤ Blocks.blockWidth c1 gamma := by
  have hHreal : 0 < (H : ℝ) := Int.cast_pos.mpr hH
  have hr : 0 < c1 / (H : ℝ) := div_pos hc1 hHreal
  have hs : Real.sqrt gamma ≤ c1 / (H : ℝ) := by
    simpa only [Real.sqrt_sq hr.le] using Real.sqrt_le_sqrt hsmall
  rw [Blocks.blockWidth, Int.le_floor, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.sqrt_pos.2 hgamma)).2
  rw [mul_comm]
  exact (le_div_iff₀ hHreal).mp hs

/-- Once the cell scales and tolerance are chosen, all three scale
inequalities hold below one positive threshold (sections/05-contraction.tex:452). -/
theorem localBlock_cellScales {Creg c1 δ : ℝ} (hCreg : 0 < Creg) (hc1 : 0 < c1)
    (hcbar : c1 ≤ min 1 (Real.log 2 / Real.log 3 / Creg)) (hδ : 0 < δ)
    (k k1 k2 : ℤ) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
      let h := Blocks.blockWidth c1 gamma
      4 * (k + k1 + k2) ≤ h ∧
        (3 : ℝ) ^ (-(h : ℝ) / 2) ≤ δ ∧
        (3 : ℝ) ^ ((Creg * Real.sqrt gamma) * (h : ℝ)) ≤ 2 := by
  let L : ℝ := -(2 * Real.log δ / Real.log 3)
  let H : ℤ := max 1 (max (4 * (k + k1 + k2)) ⌈L⌉)
  have hH : 0 < H := lt_of_lt_of_le Int.zero_lt_one (le_max_left _ _)
  have hHreal : 0 < (H : ℝ) := Int.cast_pos.mpr hH
  have hlarge : 4 * (k + k1 + k2) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hceil : ⌈L⌉ ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hL : L ≤ (H : ℝ) := (Int.le_ceil L).trans (Int.cast_le.mpr hceil)
  refine ⟨(c1 / (H : ℝ)) ^ 2, sq_pos_of_pos (div_pos hc1 hHreal), ?_⟩
  intro gamma hgamma hsmall
  dsimp only
  have hw := localBlock_width_ge hc1 hgamma hH hsmall
  refine ⟨hlarge.trans hw, ?_, localBlock_holderScaleBound hCreg hgamma hcbar⟩
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hLw : L ≤ (Blocks.blockWidth c1 gamma : ℝ) := hL.trans (Int.cast_le.mpr hw)
  have hexp : -(Blocks.blockWidth c1 gamma : ℝ) / 2 ≤ Real.log δ / Real.log 3 := by
    dsimp only [L] at hLw
    rw [mul_div_assoc] at hLw
    linarith only [hLw]
  apply (Real.rpow_le_iff_le_log (by norm_num : (0 : ℝ) < 3) hδ).2
  exact (le_div_iff₀ hlog).mp hexp

end SpontaneousStochasticity.LocalBlock
