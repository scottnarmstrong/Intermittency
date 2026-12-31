module

public import ScalarMultifractal.WeightedRecursion.Defs
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Corollaries.DissPair.Lin
import ScalarMultifractal.WeightedRecursion.Averages
import ScalarMultifractal.WeightedRecursion.Recursion

/-! # The good leaves: the sum over the shifts (Lemma 5.4)

Source: `sections/05-dimension.tex:207-208`. On `E^ι_good` the weight `ρ^{-g^ι(P)}` is at least
`ρ^{-(1-δ)(K-2)}`, so the recursion for one shift bounds the average over `E^ι_good`; and the
indicator of `E_good` is at most `(2/M_b) ∑_ι` of those of `E^ι_good`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.WeightedRecursion

variable {d : ℕ}

/-- If `g ≥ (1 - δ) k` and `0 < ρ ≤ 1`, then `1 ≤ (ρ^{1-δ})^k ρ^{-g}`. -/
private theorem one_le_rate_mul {ρ δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {k g : ℕ}
    (h : (1 - δ) * k ≤ g) : 1 ≤ (ρ ^ (1 - δ)) ^ k * ρ⁻¹ ^ g := by
  rw [← Real.rpow_mul_natCast hρ.le, inv_pow, ← Real.rpow_natCast ρ g, ← Real.rpow_neg hρ.le,
    ← Real.rpow_add hρ]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith only [h])

open Classical in
/-- **The average over the good leaves**, for `y_Q = ⨍_Q f` and the contraction factor `ρ'` on
the good cells: with `ρ = 3^d ρ'`, the average of `1_{E_good}(P) y_P^q` over the cells `P` of `I₀`
of scale `n ≤ -(n₀ + K M_b)` is at most `2 (2 ρ^{1-δ})^{K-2} y_{I₀}^q`. -/
theorem average_goodLeaf_le {M : ABKModel d} {γ q Λ ε₂ δ : ℝ} {b Mdep : ℕ} {n0 : ℤ}
    {z : Fin d → ℤ} {K : ℕ} {ω : ℤ → ShellField d} {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hint : IntegrableOn f (cube (latticePt (-n0) z) (-n0))) {ρ' : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hρ' : 0 < ρ') (hρ1 : 3 ^ d * ρ' ≤ 1) (hK : 2 ≤ K)
    (hG : ∀ ι : ℕ, ∀ j ∈ Finset.Icc 1 (K - 2), ∀ v,
      latticePt (innerScale n0 b (Mdep + b + 2) ι j) v ∈ cube (latticePt (-n0) z) (-n0) →
      IsGood M γ q Λ ε₂ b Mdep n0 z ι j v ω → IsInterior n0 z b (Mdep + b + 2) ι j v ∧
      (cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι (j + 1))
          (innerScale n0 b (Mdep + b + 2) ι j)) fun y ↦
        volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v +
          latticePt (outerScale n0 (Mdep + b + 2) ι (j + 1)) y)
          (outerScale n0 (Mdep + b + 2) ι (j + 1))) f ^ q) ≤
      ρ' * volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v)
        (outerScale n0 (Mdep + b + 2) ι j)) f ^ q)
    {n : ℤ} (hn : n ≤ -(n0 + K * (Mdep + b + 2 : ℕ))) :
    (cellAvg (cellIndex d n (-n0)) fun y ↦
      if IsGoodLeaf M γ q Λ ε₂ δ b Mdep n0 z K (latticePt (-n0) z + latticePt n y) ω then
        volumeAverage (cube (latticePt (-n0) z + latticePt n y) n) f ^ q else 0) ≤
      2 * (2 * (3 ^ d * ρ') ^ (1 - δ)) ^ (K - 2) *
        volumeAverage (cube (latticePt (-n0) z) (-n0)) f ^ q := by
  have hρ : 0 < 3 ^ d * ρ' := by positivity
  have hfin := finite_cellIndex d n (-n0)
  have hY (y : Fin d → ℤ) :
      0 ≤ volumeAverage (cube (latticePt (-n0) z + latticePt n y) n) f ^ q :=
    Real.rpow_nonneg (compare_average_nonneg hf) q
  have hKr : ((K - 2 : ℕ) : ℝ) = K - 2 := by rw [Nat.cast_sub hK, Nat.cast_two]
  -- one shift
  have hone (ι : ℕ) (hι : ι ∈ Finset.range (Mdep + b + 2)) :
      (cellAvg (cellIndex d n (-n0)) fun y ↦
        if IsGoodForShift M γ q Λ ε₂ δ b Mdep n0 z K ι (latticePt (-n0) z + latticePt n y) ω then
          volumeAverage (cube (latticePt (-n0) z + latticePt n y) n) f ^ q else 0) ≤
        (2 * (3 ^ d * ρ') ^ (1 - δ)) ^ (K - 2) *
          volumeAverage (cube (latticePt (-n0) z) (-n0)) f ^ q := by
    have hnl : n ≤ outerScale n0 (Mdep + b + 2) ι (K - 1) := by
      have h1 : ((K - 1 : ℕ) : ℤ) = K - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      have h2 : (ι : ℤ) ≤ (Mdep + b + 2 : ℕ) := Int.ofNat_le.2 (Finset.mem_range.1 hι).le
      rw [outerScale, h1]
      linarith only [hn, h2]
    have h := average_leaves_le hf hint hq hρ' hK (hG ι) hnl
    have hc : 0 ≤ ((3 ^ d * ρ') ^ (1 - δ)) ^ (K - 2) := by positivity
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h hc).trans_eq (by rw [mul_pow]; ring))
    rw [← dpair_cellAvg_const_mul hfin]
    refine dpair_cellAvg_mono hfin fun y ↦ ?_
    rw [← mul_assoc]
    split_ifs with hg
    · refine le_mul_of_one_le_left (hY y) (one_le_rate_mul hρ hρ1 ?_)
      rw [hKr]
      exact hg
    · exact mul_nonneg (by positivity) (hY y)
  -- the average over the shifts
  have hMb : (0 : ℝ) < (Mdep + b + 2 : ℕ) / 2 := by positivity
  have hsum := div_le_div_of_nonneg_right (Finset.sum_le_sum hone) hMb.le
  rw [← dpair_cellAvg_finset_sum hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  refine le_trans (dpair_cellAvg_mono hfin fun y ↦ ?_) (hsum.trans_eq (by field_simp))
  rw [le_div_iff₀ hMb, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hg
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hg (hY y)
  · rw [zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hY y)

end ScalarMultifractal.WeightedRecursion
