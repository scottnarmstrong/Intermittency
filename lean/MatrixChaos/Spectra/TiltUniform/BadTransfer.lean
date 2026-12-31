module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Scale comparisons for the bad-cell transfer in `12-spectra.tex:161–163`. -/

public section

open Filter
open scoped ENNReal

namespace MatrixChaos.Spectra

/-- Transferring a multiplicative bound on finite-depth masses to their approximated limits. -/
theorem tiltMass_le_of_finiteDepth_comparison {A B a b C ε : ℝ} (hC : 0 ≤ C)
    (ha : |A - a| ≤ ε) (hb : |B - b| ≤ ε) (hab : a ≤ C * b) :
    A ≤ C * B + (1 + C) * ε := by
  have h₂ : b ≤ B + ε := by linarith only [(abs_le.mp hb).1]
  linarith only [(abs_le.mp ha).2, hab, mul_le_mul_of_nonneg_left h₂ hC]

/-- At sufficiently large depths, the comparison of tilt masses and the (O(1/t))
changes in the level and the rate transfer all three bad-cell tests at tolerance `δ/2`.
The first two masses refer to the same underlying measure at both tilts. -/
theorem nearbyTilt_goodCell_of_comparison {d δ C A B : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∀ᶠ t : ℝ in atTop, ∀ {α α' I I' : ℝ}, 0 ≤ I →
      |α - α'| ≤ A / t → |I - I'| ≤ B / t →
      ∀ {m₁ m₃ : ℝ≥0∞} {S S' : ℝ},
        m₁ ∈ Set.Icc (ENNReal.ofReal (Real.exp (-(α' + δ / 2) * t)))
          (ENNReal.ofReal (Real.exp (-(α' - δ / 2) * t))) →
        m₃ ∈ Set.Icc (ENNReal.ofReal (Real.exp (-(α' + δ / 2) * t)))
          (ENNReal.ofReal (Real.exp (-(α' - δ / 2) * t))) →
        S' ≤ Real.exp (-(d - I' - δ / 2) * t) →
        S ≤ C * S' + (1 + C) * Real.exp (-(d + 2) * t) →
        m₁ ∈ Set.Icc (ENNReal.ofReal (Real.exp (-(α + δ) * t)))
          (ENNReal.ofReal (Real.exp (-(α - δ) * t))) ∧
        m₃ ∈ Set.Icc (ENNReal.ofReal (Real.exp (-(α + δ) * t)))
          (ENNReal.ofReal (Real.exp (-(α - δ) * t))) ∧
        S ≤ Real.exp (-(d - I - δ) * t) := by
  let L : ℝ := Real.log (C + (1 + C) + 1)
  have hL : Real.exp L = C + (1 + C) + 1 := Real.exp_log (by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * A / δ),
    eventually_ge_atTop (2 * (B + L) / δ)] with t ht htA htB
  intro α α' I I' hI hα hII m₁ m₃ S S' hm₁ hm₃ hS' hS
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hαt := (le_div_iff₀ ht0).1 hα
  have hIt := (le_div_iff₀ ht0).1 hII
  have hAt := (div_le_iff₀ hδ).1 htA
  have hBt := (div_le_iff₀ hδ).1 htB
  have hdiff : |α - α'| ≤ δ / 2 := by
    apply (mul_le_mul_iff_left₀ ht0).mp
    nlinarith only [hαt, hAt]
  have hsub : Set.Icc (ENNReal.ofReal (Real.exp (-(α' + δ / 2) * t)))
        (ENNReal.ofReal (Real.exp (-(α' - δ / 2) * t))) ⊆
      Set.Icc (ENNReal.ofReal (Real.exp (-(α + δ) * t)))
        (ENNReal.ofReal (Real.exp (-(α - δ) * t))) := by
    have H := abs_le.mp hdiff
    refine Set.Icc_subset_Icc (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    · exact mul_le_mul_of_nonneg_right (by linarith only [H.1]) ht0.le
    · exact mul_le_mul_of_nonneg_right (by linarith only [H.2]) ht0.le
  refine ⟨hsub hm₁, hsub hm₃, hS.trans ?_⟩
  let u := -(d - I - δ) * t
  have hI't : (I' - I) * t ≤ B := by
    rw [abs_sub_comm] at hIt
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le).trans hIt
  have he₁ : -(d - I' - δ / 2) * t ≤ u - L := by
    dsimp only [u]
    nlinarith only [hI't, hBt]
  have he₂ : -(d + 2) * t ≤ u - L := by
    dsimp only [u]
    nlinarith only [hBt, mul_nonneg hI ht0.le, hB, ht0.le,
      mul_nonneg hδ.le ht0.le]
  calc
    _ ≤ C * Real.exp (u - L) + (1 + C) * Real.exp (u - L) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hS'.trans (Real.exp_le_exp.mpr he₁)) hC)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he₂) (by linarith))
    _ ≤ Real.exp L * Real.exp (u - L) := by
      rw [← add_mul, hL]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm L, sub_add_cancel]

end MatrixChaos.Spectra
