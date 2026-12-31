module

public import SpontaneousStochasticity.LocalBlock.GroupMultiplicity
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Summing the child errors with the parent volume normalization -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open scoped ENNReal

/-- Summing child errors and changing from child to parent volume
keeps one copy of the full-carrier fine score average. -/
theorem localBlock_groupRemainder_le {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (Creg : ℝ) (ν : {v : ℝ // 0 < v}) (ω : ShellSequence d) (m k k1 : ℤ)
    (hk : 0 ≤ k) (hk1 : 0 ≤ k1) (Z : Finset (Fin d → ℤ))
    (hZ : (Z.card : ℝ) ≤ ((3 : ℝ) ^ (k1 + 1)) ^ d)
    (f : (Fin d → ℤ) → ℝ) (K : ℝ) (hK : 0 ≤ K) :
    let b := (3 : ℝ) ^ (m + k - 1)
    let y (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
    let x (i : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun j => (i j : ℝ)
    let V (n : ℤ) := (volume (openCube (0 : Vec d) ((3 : ℝ) ^ n))).toReal
    let Y := localBlock_groupNeighbors m k (Z.image y)
    (∀ l ∈ Z, |f l| ≤ V m / V (m + k) * K *
      ∑ i ∈ localBlock_fineNeighbors m k (y l),
        (Pairing.localPairingRandomScore hP Creg m ν (x i) ω).toReal) →
    V (m + k) / V (m + k + k1) * |∑ l ∈ Z, f l| ≤
      ((147 : ℝ) ^ d * K) * localBlock_scoreAverage hP Creg m ν Y ω := by
  intro b y x V Y hf
  let g (z : Vec d) := (Pairing.localPairingRandomScore hP Creg m ν z ω).toReal
  let J := localBlock_scoreAverage hP Creg m ν Y ω
  have hv (r : ℤ) : V r = ((3 : ℝ) ^ r) ^ d := by
    dsimp only [V]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hv₀ (r : ℤ) : 0 < V r := by rw [hv]; positivity
  have hcard : V m / V (m + k + k1) * (Y.card : ℝ) ≤ (21 : ℝ) ^ d :=
    localBlock_groupNeighbor_volume_card_le m k k1 hk hk1 Z hZ
  have hs : ∑ l ∈ Z, ∑ i ∈ localBlock_fineNeighbors m k (y l), g (x i) ≤
      (7 : ℝ) ^ d * ∑ z ∈ Y, g z :=
    localBlock_groupNeighbor_sum_le m k hk Z g (fun _ => ENNReal.toReal_nonneg)
  have he : ∑ z ∈ Y, g z = (Y.card : ℝ) * J := by
    by_cases hz : Y.card = 0
    · simp [Finset.card_eq_zero.mp hz]
    · have hY : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hz
      change _ = (Y.card : ℝ) * ((Y.card : ℝ)⁻¹ * ∑ z ∈ Y, g z)
      rw [← mul_assoc, mul_inv_cancel₀ hY, one_mul]
  have hJ : 0 ≤ J := by
    dsimp only [J, localBlock_scoreAverage]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hnon : 0 ≤ V m / V (m + k) * K := by have := hv₀ m; have := hv₀ (m + k); positivity
  have hnon' : 0 ≤ V (m + k) / V (m + k + k1) :=
    div_nonneg (hv₀ _).le (hv₀ _).le
  calc
    _ ≤ V (m + k) / V (m + k + k1) * ∑ l ∈ Z, |f l| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hnon'
    _ ≤ V (m + k) / V (m + k + k1) *
        ∑ l ∈ Z, (V m / V (m + k) * K) * ∑ i ∈ localBlock_fineNeighbors m k (y l), g (x i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) hnon'
    _ ≤ V (m + k) / V (m + k + k1) * ((V m / V (m + k) * K) * ((7 : ℝ) ^ d * ∑ z ∈ Y, g z)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hnon) hnon'
    _ = (V m / V (m + k + k1) * (Y.card : ℝ)) * ((7 : ℝ) ^ d * K * J) := by
      rw [he]
      field_simp [(hv₀ (m + k)).ne', (hv₀ (m + k + k1)).ne']
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (7 : ℝ) ^ d * K * J)
      exact hh.trans_eq (by rw [← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num [J])

end SpontaneousStochasticity.LocalBlock
