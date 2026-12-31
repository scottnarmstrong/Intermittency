module

public import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Measure.Basic

/-! # The sum of interior cell volumes -/

public section

namespace SpontaneousStochasticity.Bilinear

open Homogenization MeasureTheory Set
open scoped ENNReal

/-- The cells of side a may overlap. The cells with the same centers and
side a/3 are disjoint, giving the factor 3^d in sections/06-rate.tex:394. -/
theorem bilinear_interior_volume_le {d : ℕ} {a R : ℝ} (ha : 0 < a)
    (Z : Finset (Fin d → ℤ)) :
    let z (k : Fin d → ℤ) : Vec d := fun i => (a / 3) * (k i : ℝ)
    (∀ k ∈ Z, openCube (z k) (9 * a) ⊆ openCube 0 R) →
      ∑ k ∈ Z, (volume (openCube (z k) a)).toReal ≤
        (3 : ℝ) ^ d * (volume (openCube (0 : Vec d) R)).toReal := by
  intro z hZ
  classical
  let Q (k : Fin d → ℤ) := openCube (z k) (a / 3)
  let U := openCube (0 : Vec d) R
  have ha₃ : 0 < a / 3 := div_pos ha (by norm_num)
  have hm (k : Fin d → ℤ) : MeasurableSet (Q k) := by
    dsimp only [Q]
    rw [Classical.openCube_eq_supBall _ ha₃]
    exact Metric.isOpen_ball.measurableSet
  have hd : (Z : Set (Fin d → ℤ)).PairwiseDisjoint Q := by
    intro k _ l _ hkl
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! h
      exact hkl (funext h)
    refine disjoint_left.2 fun x hx hy => ?_
    have hx' := hx i (mem_univ i)
    have hy' := hy i (mem_univ i)
    change (a / 3) * (k i : ℝ) - (a / 3) / 2 < x i ∧
      x i < (a / 3) * (k i : ℝ) + (a / 3) / 2 at hx'
    change (a / 3) * (l i : ℝ) - (a / 3) / 2 < x i ∧
      x i < (a / 3) * (l i : ℝ) + (a / 3) / 2 at hy'
    rcases lt_or_gt_of_ne hi with h | h
    · have hcast : (k i : ℝ) + 1 ≤ (l i : ℝ) := by
        exact_mod_cast Int.add_one_le_of_lt h
      have hsep := mul_le_mul_of_nonneg_left hcast ha₃.le
      linarith only [hx'.2, hy'.1, hsep]
    · have hcast : (l i : ℝ) + 1 ≤ (k i : ℝ) := by
        exact_mod_cast Int.add_one_le_of_lt h
      have hsep := mul_le_mul_of_nonneg_left hcast ha₃.le
      linarith only [hx'.1, hy'.2, hsep]
  have hsub : (⋃ k ∈ Z, Q k) ⊆ U := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨k, hk, hx⟩ := hx
    apply hZ k hk
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    dsimp only [Q] at hx
    rw [Classical.openCube_eq_supBall _ ha₃, Metric.mem_ball] at hx
    exact Metric.mem_ball.2 (hx.trans_le (by linarith only [ha]))
  have hsum : ∑ k ∈ Z, volume (Q k) ≤ volume U := by
    rw [← measure_biUnion_finset hd (fun k _ => hm k)]
    exact measure_mono hsub
  have hfin : volume U ≠ ⊤ := by
    by_cases hR : 0 < R
    · dsimp only [U]
      rw [Classical.volume_openCube_side _ hR]
      exact ENNReal.ofReal_ne_top
    · refine ne_top_of_le_ne_top ?_ (measure_mono
        (show U ⊆ openCube 0 1 from fun x hx i hi => ?_))
      · rw [Classical.volume_openCube_side _ (by norm_num : (0 : ℝ) < 1)]
        exact ENNReal.ofReal_ne_top
      · have hh := hx i hi
        change 0 - R / 2 < x i ∧ x i < 0 + R / 2 at hh
        change 0 - 1 / 2 < x i ∧ x i < 0 + 1 / 2
        exact ⟨by linarith only [hh.1, le_of_not_gt hR], by linarith only [hh.2, le_of_not_gt hR]⟩
  have hreal := ENNReal.toReal_mono hfin hsum
  rw [ENNReal.toReal_sum (fun k _ => by
    dsimp only [Q]
    rw [Classical.volume_openCube_side _ ha₃]
    exact ENNReal.ofReal_ne_top)] at hreal
  have hvol (k : Fin d → ℤ) :
      (volume (openCube (z k) a)).toReal = (3 : ℝ) ^ d * (volume (Q k)).toReal := by
    dsimp only [Q]
    rw [Classical.volume_openCube_side _ ha₃, Classical.volume_openCube_side _ ha,
      ENNReal.toReal_ofReal (pow_nonneg ha.le _), ENNReal.toReal_ofReal (pow_nonneg ha₃.le _),
      ← mul_pow]
    congr 1
    ring
  simp_rw [hvol, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hreal (by positivity)

end SpontaneousStochasticity.Bilinear
