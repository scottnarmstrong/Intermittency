module

public import IntermittentField.Exponents.Projections.Face
import Mathlib.MeasureTheory.Measure.Real

/-!
# Counting the boundary layer

A descendant of side `h` that meets the layer of thickness `3h` lies entirely
inside the layer of thickness `4h`. The latter has relative volume at most
`8d h / L`, where `L` is the parent side.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace IntermittentField

noncomputable section

/-- Descendants meeting the outer layer of thickness three descendant sides. -/
def incLowerLayer {d : ℕ} (Q : TriadicCube d) (j : ℕ) : Finset (TriadicCube d) := by
  classical
  exact (descendantsAtDepth Q j).filter fun T ↦
    ∃ x ∈ cubeSet T, cubeRadius Q - 3 * (cubeScaleFactor Q / 3 ^ j) < ‖x - cubeCenter Q‖

/-- Membership in the selected layer is characterized over the half-open descendant. -/
theorem mem_incLowerLayer {d : ℕ} {Q T : TriadicCube d} {j : ℕ} :
    T ∈ incLowerLayer Q j ↔ T ∈ descendantsAtDepth Q j ∧
      ∃ x ∈ cubeSet T, cubeRadius Q - 3 * (cubeScaleFactor Q / 3 ^ j) < ‖x - cubeCenter Q‖ := by
  classical
  rw [incLowerLayer, Finset.mem_filter]

/-- At depth at least two the fraction of descendants in the layer is at most `8d / 3^j`. -/
theorem incLowerLayer_card {d : ℕ} (Q : TriadicCube d) {j : ℕ} (hj : 2 ≤ j) :
    ((incLowerLayer Q j).card : ℝ) / (descendantsAtDepth Q j).card ≤ (8 * d : ℝ) / 3 ^ j := by
  classical
  let L := cubeScaleFactor Q
  let N := (3 : ℝ) ^ j
  let t := 4 / N
  have hL : 0 < L := by dsimp [L, cubeScaleFactor]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hN₉ : 9 ≤ N := by
    exact (by norm_num : (9 : ℝ) = 3 ^ 2).le.trans
      (pow_le_pow_right₀ (by norm_num) hj)
  have ht₁ : t ≤ 1 / 2 := by dsimp [t]; apply (div_le_iff₀ hN).2; linarith only [hN₉]
  have hscale {T : TriadicCube d} (hT : T ∈ descendantsAtDepth Q j) :
      cubeScaleFactor T = L / N := by
    rw [cubeScaleFactor, scale_eq_sub_of_mem_descendantsAtDepth hT, zpow_sub₀ (by norm_num),
      zpow_natCast]
    rfl
  have hrad {T : TriadicCube d} (hT : T ∈ descendantsAtDepth Q j) :
      2 * cubeRadius T = L / N := by rw [← cubeScaleFactor_eq_two_mul_cubeRadius, hscale hT]
  have hsub : (⋃ T ∈ incLowerLayer Q j, cubeSet T) ⊆ cubeBoundaryLayer Q t := by
    intro y hy
    obtain ⟨T, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨hT, hyT⟩ := Set.mem_iUnion.1 hy
    obtain ⟨hT, x, hxT, hx⟩ := mem_incLowerLayer.1 hT
    refine ⟨cubeSet_subset_of_mem_descendantsAtDepth hT hyT, fun hy' ↦ ?_⟩
    have hybound : ‖y - cubeCenter Q‖ ≤ cubeRadius Q - t * L := by
      have hR : 0 ≤ cubeRadius Q - t * L := by
        dsimp only [cubeRadius, L]
        nlinarith only [ht₁, hL]
      refine (pi_norm_le_iff_of_nonneg hR).2 fun i ↦ ?_
      have hi := hy' i
      change |y i - cubeCenter Q i| ≤ cubeRadius Q - t * L
      rw [abs_le]
      simp only [cubeCenter, cubeRadius, L]
      constructor <;> nlinarith only [hi.1, hi.2]
    have hxy : ‖x - y‖ ≤ L / N := by
      have hxt := Metric.mem_closedBall.1 (cubeSet_subset_closedBall T hxT)
      have hyt := Metric.mem_closedBall.1 (cubeSet_subset_closedBall T hyT)
      rw [← dist_eq_norm, ← hrad hT]
      exact (dist_triangle_right x y (cubeCenter T)).trans (by linarith only [hxt, hyt])
    have htri := norm_sub_le (x - y) (cubeCenter Q - y)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (cubeCenter Q) y] at htri
    have htL : t * L = 4 * (L / N) := by dsimp [t]; ring
    dsimp only [L, N] at hxy htL
    linarith only [hx, hybound, hxy, htri, htL]
  have hvol :
      (volume (⋃ T ∈ incLowerLayer Q j, cubeSet T)).toReal =
        ((incLowerLayer Q j).card : ℝ) * (L / N) ^ d := by
    have hp : (↑(incLowerLayer Q j) : Set (TriadicCube d)).PairwiseDisjoint cubeSet := by
      intro S hS T hT hST
      exact pairwiseDisjoint_descendantsAtDepth Q j
        (mem_incLowerLayer.1 hS).1 (mem_incLowerLayer.1 hT).1 hST
    rw [← measureReal_def, measureReal_biUnion_finset hp (fun T _ ↦ measurableSet_cubeSet T)
      (fun T _ ↦ (volume_cubeSet_lt_top T).ne)]
    calc
      _ = ∑ _T ∈ incLowerLayer Q j, (L / N) ^ d := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [measureReal_def, volume_cubeSet_toReal, cubeVolume, hscale (mem_incLowerLayer.1 hT).1]
      _ = _ := by simp
  have hb := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset (cubeBoundaryLayer_subset_cubeSet Q t) (volume_cubeSet_lt_top Q).ne)
  simp only [measureReal_def, hvol, volume_cubeBoundaryLayer_toReal_of_nonneg_le_half Q ht ht₁,
    cubeVolume] at hb
  have hb' : (↑(incLowerLayer Q j).card : ℝ) * (L / N) ^ d ≤
      (2 * t * d) * L ^ d := by
    have hBern : 1 + (d : ℝ) * (-(2 * t)) ≤ (1 + -(2 * t)) ^ d :=
      one_add_mul_le_pow (by linarith only [ht₁]) d
    change 1 + (d : ℝ) * (-(2 * t)) ≤ (1 - 2 * t) ^ d at hBern
    rw [mul_pow] at hb
    exact hb.trans (by nlinarith only [mul_le_mul_of_nonneg_right hBern (pow_nonneg hL.le d)])
  have hNpow : (↑(descendantsAtDepth Q j).card : ℝ) = N ^ d := by
    rw [descendantsAtDepth_card]
    push_cast
    dsimp only [N]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [div_pow] at hb'
  rw [hNpow]
  have hdiv : ((incLowerLayer Q j).card : ℝ) / N ^ d * L ^ d ≤ (2 * t * d) * L ^ d := by
    calc
      _ = ((incLowerLayer Q j).card : ℝ) * (L ^ d / N ^ d) := by ring
      _ ≤ _ := hb'
  have he := le_of_mul_le_mul_right hdiv (by positivity : 0 < L ^ d)
  convert he using 1
  dsimp [t, N]
  ring

end

end IntermittentField
