module

public import SpontaneousStochasticity.LocalBlock.WindowLoad
import all SpontaneousStochasticity.LocalBlock.UpperEvent
import all SpontaneousStochasticity.LocalBlock.FinePairNorm

/-! # The recentered load on a child inside a good upper parent -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff
open Interfaces.Blocksetup Pairing
open scoped ENNReal Matrix.Norms.Elementwise

/-- Lowering the Hölder normalization scale while restricting the
window cannot increase the normalized load. Moving three scales up
costs at most (27). -/
theorem localBlock_rescaleHolderLoad_le {d : ℕ} (j n : ℤ) (hj : j ≤ n + 3)
    {β σ : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hσ : 0 < σ)
    (F : Vec d → Vec d) {Q U : Set (Vec d)} (hQU : Q ⊆ U) :
    ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
        pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F) ≤
      27 * (ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ))) *
          pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)) := by
  have ha : (1 - β) * (j : ℝ) ≤ 3 + (1 - β) * (n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (Int.cast_le.mpr hj) (sub_nonneg.mpr hβ')
    push_cast at hh
    nlinarith only [hh, hβ]
  have hscale : (3 : ℝ) ^ ((1 - β) * (j : ℝ)) ≤ 27 * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha).trans_eq ?_
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_ofNat]
    norm_num
  have hW : ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) ≤
      27 * ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ))) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hscale
      (inv_nonneg.mpr hσ.le)).trans_eq (by ring))
  exact (mul_le_mul' hW (localBlock_holderSeminorm_restrict hQU _ _)).trans_eq
    (mul_assoc _ _ _)

/-- The upper derivative bound on the parent controls the same
derivative gauge on an included child window. -/
theorem localBlock_childDerivativeSize_le {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h r j : ℤ) (hj : j ≤ r) (z y : Vec d)
    (ω : ShellSequence d) (δ : ℝ) (hδ : 0 ≤ δ)
    (hs : openCube y ((3 : ℝ) ^ j) ⊆ openCube z ((3 : ℝ) ^ r))
    (hUpper : Blocks.blockDerivativeSize r z (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ δ) :
    Blocks.blockDerivativeSize j y (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ 2 * δ := by
  let f := Blocks.normalizedUpperBlock P hP ν m h 0 ω
  have hg (x : Vec d) (hx : x ∈ ({z} : Finset (Vec d))) :
      Blocks.blockDerivativeSize r x f ≤ δ := by
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact hUpper
  have hcover (x : Vec d) (hx : x ∈ openCube y ((3 : ℝ) ^ j)) :
      ∃ w ∈ ({z} : Finset (Vec d)), x ∈ openCube w ((3 : ℝ) ^ r) :=
    ⟨z, Finset.mem_singleton_self _, hs hx⟩
  have hG := localBlock_coverDerivativeSize f
    (localBlock_normalizedUpperBlock_contDiff hP ν m h ω) r j y {z} (M := δ) hg hcover
  have h₁ : (3 : ℝ) ^ (j - r) ≤ 1 := by
    simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (show j - r ≤ 0 by omega)
  have h₂ : (3 : ℝ) ^ (2 * (j - r)) ≤ 1 := by
    simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (show 2 * (j - r) ≤ 0 by omega)
  exact hG.trans (mul_le_mul_of_nonneg_right (by linarith only [h₁, h₂]) hδ)

end SpontaneousStochasticity.LocalBlock
