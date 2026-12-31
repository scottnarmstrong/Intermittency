module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Translations of a box indicator

`sections/07-inviscid.tex:183`. For the box `A = {x : ‖x - c‖_∞ < r}` of `ℝ^d` (Euclidean coordinates),
`∫ |𝟙_A(x+h) - 𝟙_A(x)|² dx ≤ 2 (|B_{r+‖h‖}| - |A|)` and `≤ 2|A|`, and the volume of the box.
-/

public section

namespace IntermittentField

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The box of sup-radius `r` about `c`, in Euclidean coordinates. -/
@[expose] def sgpairBox (c : Fin d → ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Metric.ball c r

/-- Boxes are measurable. -/
theorem sgpair_measurableSet_box (c : Fin d → ℝ) (r : ℝ) : MeasurableSet (sgpairBox c r) :=
  (PiLp.volume_preserving_ofLp (Fin d)).measurable Metric.isOpen_ball.measurableSet

/-- The volume of a box of sup-radius `r > 0`. -/
theorem sgpair_volume_box (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (sgpairBox c r) = ENNReal.ofReal ((2 * r) ^ d) := by
  rw [sgpairBox, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet, Real.volume_pi_ball c hr]
  simp

/-- The sup norm of the coordinates is at most the Euclidean norm. -/
theorem sgpair_norm_ofLp_le (h : EuclideanSpace ℝ (Fin d)) : ‖WithLp.ofLp h‖ ≤ ‖h‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg h)).2 fun i ↦ PiLp.norm_apply_le h i

/-- Translations of a box indicator: the integral of the squared difference is at most twice the
volume of the shell `B_{r+‖h‖} \ A`. -/
theorem sgpair_translate_le (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (h : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x, ‖(sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) (x + h) -
      (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ 2 ≤
      2 * (volume (sgpairBox c (r + ‖h‖)) - volume (sgpairBox c r)) := by
  set W := sgpairBox c (r + ‖h‖) \ sgpairBox c r with hW
  have hWm : MeasurableSet W := (sgpair_measurableSet_box _ _).diff (sgpair_measurableSet_box _ _)
  have hsub : sgpairBox c r ⊆ sgpairBox c (r + ‖h‖) := fun x hx ↦
    Metric.ball_subset_ball (by linarith [norm_nonneg h]) hx
  have hfin : volume (sgpairBox c r) ≠ ⊤ := by rw [sgpair_volume_box c hr]; exact ENNReal.ofReal_ne_top
  have hv : volume W = volume (sgpairBox c (r + ‖h‖)) - volume (sgpairBox c r) :=
    measure_sdiff hsub (sgpair_measurableSet_box _ _).nullMeasurableSet hfin
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d), ‖(sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) (x + h) -
      (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ 2 ≤
      W.indicator (fun _ ↦ (1 : ℝ≥0∞)) x + W.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + h) := fun x ↦ by
    have h1 : ∀ y : EuclideanSpace ℝ (Fin d), y ∈ sgpairBox c r → y + h ∈ sgpairBox c (r + ‖h‖) := fun y hy ↦ by
      simp only [sgpairBox, Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hy ⊢
      calc _ = ‖(WithLp.ofLp y - c) + WithLp.ofLp h‖ := by simp [add_sub_right_comm]
        _ ≤ _ := norm_add_le _ _
        _ < _ := add_lt_add_of_lt_of_le hy (sgpair_norm_ofLp_le h)
    have h2 : ∀ y : EuclideanSpace ℝ (Fin d), y + h ∈ sgpairBox c r → y ∈ sgpairBox c (r + ‖h‖) := fun y hy ↦ by
      simp only [sgpairBox, Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hy ⊢
      have e : ‖WithLp.ofLp y - c‖ = ‖(WithLp.ofLp (y + h) - c) - WithLp.ofLp h‖ := by
        congr 1
        simp only [WithLp.ofLp_add]
        abel
      calc _ = _ := e
        _ ≤ _ := norm_sub_le _ _
        _ < _ := add_lt_add_of_lt_of_le hy (sgpair_norm_ofLp_le h)
    by_cases hx : x ∈ sgpairBox c r <;> by_cases hy : x + h ∈ sgpairBox c r
    · simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    · have hw : x + h ∈ W := ⟨h1 x hx, hy⟩
      simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hy, Set.indicator_of_mem hw]
    · have hw : x ∈ W := ⟨h2 x hy, hx⟩
      simp [Set.indicator_of_notMem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hw]
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  calc _ ≤ ∫⁻ x, W.indicator (fun _ ↦ (1 : ℝ≥0∞)) x + W.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + h) :=
        lintegral_mono hpt
    _ = 2 * volume W := by
        rw [lintegral_add_left (measurable_const.indicator hWm),
          lintegral_add_right_eq_self (fun x ↦ W.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) h]
        simp [lintegral_indicator hWm, two_mul]
    _ = _ := by rw [hv]

/-- The same integral is at most `2 |A|`. -/
theorem sgpair_translate_le_two (c : Fin d → ℝ) (r : ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x, ‖(sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) (x + h) -
      (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ 2 ≤ 2 * volume (sgpairBox c r) := by
  have hm := sgpair_measurableSet_box c r
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d), ‖(sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) (x + h) -
      (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ 2 ≤ (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
      (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + h) := fun x ↦ by
    by_cases hx : x ∈ sgpairBox c r <;> by_cases hy : x + h ∈ sgpairBox c r <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hy]
  calc _ ≤ ∫⁻ x, (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
        (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + h) := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_add_left (measurable_const.indicator hm),
          lintegral_add_right_eq_self (fun x ↦ (sgpairBox c r).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) h]
        simp [lintegral_indicator hm, two_mul]

end IntermittentField
