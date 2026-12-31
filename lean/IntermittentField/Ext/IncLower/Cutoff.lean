module

public import IntermittentField.Exponents.Projections.Face
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Cutoffs for the increment lower bound

The cutoff is linear in the distance from the edge of the inner cube, clipped to `[0, 1]`.
Its forward segment average keeps the Lipschitz bound and enlarges the boundary layer
by at most the length of the increment.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open scoped NNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The cutoff of a cube of half-side `R`, with a margin and transition width both equal to `h`. -/
@[expose] def incLowerCutoff (c : Vec d) (R h : ℝ) (x : Vec d) : ℝ :=
  max (min 1 ((R - h - ‖x - c‖) / h)) 0

/-- Average a test function along the segment from `x` to `x - r • v`. -/
@[expose] def incLowerSegmentAvg (φ : Vec d → ℝ) (r : ℝ) (v x : Vec d) : ℝ :=
  (∫ t in (0 : ℝ)..r, φ (x - t • v)) / r

/-- The cutoff has range `[0,1]`, is supported away from the boundary and equals one in the core. -/
theorem incLowerCutoff_properties (c : Vec d) (R : ℝ) (h : ℝ≥0) (hh : 0 < h) :
    LipschitzWith h⁻¹ (incLowerCutoff c R h) ∧
      (∀ x, incLowerCutoff c R h x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, R - h ≤ ‖x - c‖ → incLowerCutoff c R h x = 0) ∧
      (∀ x, ‖x - c‖ ≤ R - 2 * h → incLowerCutoff c R h x = 1) := by
  have hh' : 0 < (h : ℝ) := hh
  refine ⟨?_, fun x ↦ ⟨le_max_right _ _, max_le (min_le_left _ _) zero_le_one⟩, ?_, ?_⟩
  · have hlip : LipschitzWith h⁻¹ (fun x : Vec d ↦ (R - (h : ℝ) - ‖x - c‖) / (h : ℝ)) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hh', NNReal.coe_inv, ← div_eq_inv_mul]
      apply div_le_div_of_nonneg_right _ hh'.le
      simpa only [sub_sub_sub_cancel_left, abs_sub_comm, dist_eq_norm] using
        (abs_norm_sub_norm_le (x - c) (y - c)).trans_eq (congrArg norm (sub_sub_sub_cancel_right x y c))
    exact (hlip.const_min 1).max_const 0
  · intro x hx
    unfold incLowerCutoff
    exact max_eq_right ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hh'.le))
  · intro x hx
    unfold incLowerCutoff
    rw [min_eq_left, max_eq_left zero_le_one]
    rw [le_div_iff₀ hh']
    linarith only [hx]

/-- Segment averaging preserves the Lipschitz constant and the range of the cutoff. -/
theorem incLowerSegmentAvg_properties {φ : Vec d → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (hI : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r)
    (v : Vec d) :
    LipschitzWith K (incLowerSegmentAvg φ r v) ∧
      ∀ x, incLowerSegmentAvg φ r v x ∈ Set.Icc (0 : ℝ) 1 := by
  have hcont (x : Vec d) : Continuous (fun t : ℝ ↦ φ (x - t • v)) :=
    hφ.continuous.comp (by fun_prop)
  refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [Real.dist_eq]
    simp only [incLowerSegmentAvg, ← sub_div, abs_div, abs_of_pos hr,
      ← intervalIntegral.integral_sub ((hcont x).intervalIntegrable _ _)
        ((hcont y).intervalIntegrable _ _)]
    apply (div_le_iff₀ hr).2
    refine (intervalIntegral.abs_integral_le_integral_abs hr.le).trans ?_
    have hb := intervalIntegral.integral_mono_on hr.le
      (((hcont x).sub (hcont y)).abs.intervalIntegrable 0 r)
      (continuous_const.intervalIntegrable 0 r : IntervalIntegrable (fun _ ↦ (K : ℝ) * dist x y) volume 0 r)
      (fun t _ ↦ by
        simpa only [Pi.sub_apply, Real.dist_eq, dist_sub_right] using hφ.dist_le_mul (x - t • v) (y - t • v))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm r] at hb
    exact hb
  · exact div_nonneg
      (intervalIntegral.integral_nonneg hr.le fun t _ ↦ (hI _).1) hr.le
  · apply (div_le_iff₀ hr).2
    have hb := intervalIntegral.integral_mono_on hr.le ((hcont x).intervalIntegrable 0 r)
      (continuous_const.intervalIntegrable 0 r : IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume 0 r)
      (fun t _ ↦ (hI _).2)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, one_mul] using hb

/-- Averaging the cutoff along a displacement of length at most `h` leaves it equal to one
up to a layer of width `3h`. -/
theorem incLowerSegmentAvg_eq_one (c : Vec d) (R : ℝ) {h : ℝ≥0} (hh : 0 < h) {r : ℝ}
    (hr : 0 < r) (hrh : r ≤ h) {v x : Vec d} (hv : ‖v‖ ≤ 1) (hx : ‖x - c‖ ≤ R - 3 * h) :
    incLowerSegmentAvg (incLowerCutoff c R h) r v x = 1 := by
  have heq : Set.EqOn (fun t : ℝ ↦ incLowerCutoff c R h (x - t • v)) (fun _ ↦ 1) (Set.uIcc 0 r) := by
    intro t ht
    rw [Set.uIcc_of_le hr.le] at ht
    apply (incLowerCutoff_properties c R h hh).2.2.2
    have htv : ‖t • v‖ ≤ h := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ((mul_le_mul_of_nonneg_left hv ht.1).trans_eq (mul_one t)).trans (ht.2.trans hrh)
    rw [sub_right_comm x]
    exact (norm_sub_le _ _).trans (by linarith only [hx, htv])
  rw [incLowerSegmentAvg, intervalIntegral.integral_congr heq, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, div_self hr.ne']

end

end IntermittentField
