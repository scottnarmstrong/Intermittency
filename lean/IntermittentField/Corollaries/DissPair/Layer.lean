module

public import IntermittentField.Corollaries.DissPair.Geom
import AnomalousScaling.Model.Core.Facts

/-! # The volume of a thin shell `{(u, u') ∈ P × ℝ^d : | |u - u'|_∞ - t | < 2s}` -/

public section

open MeasureTheory Homogenization
open AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d : ℕ}

theorem measurableSet_dpairShell (x : Vec d) (n : ℤ) (t s : ℝ) :
    MeasurableSet (dpairShell x n t s) := by
  refine (measurableSet_cube x n).preimage measurable_fst |>.inter ?_
  exact measurableSet_lt (continuous_abs.comp ((continuous_norm.comp
    (continuous_fst.sub continuous_snd)).sub continuous_const)).measurable measurable_const

/-- The shell has volume at most `|P|` times the volume of an annulus of `|·|_∞`. -/
theorem volume_dpairShell_le (x : Vec d) (n : ℤ) {t s : ℝ} (hs : 0 ≤ s) (ht : 2 * s < t) :
    volume (dpairShell x n t s) ≤
      volume (cube x n) * ENNReal.ofReal ((2 * (t + 2 * s)) ^ d - (2 * (t - 2 * s)) ^ d) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_dpairShell x n t s)]
  have hr : 0 < t - 2 * s := by linarith
  have hslice : ∀ u : Vec d, u ∈ cube x n → volume (Prod.mk u ⁻¹' dpairShell x n t s) ≤
      ENNReal.ofReal ((2 * (t + 2 * s)) ^ d - (2 * (t - 2 * s)) ^ d) := by
    intro u hu
    have hsub : Prod.mk u ⁻¹' dpairShell x n t s ⊆
        Metric.closedBall u (t + 2 * s) \ Metric.ball u (t - 2 * s) := by
      intro u' h
      obtain ⟨-, h⟩ := h
      have h := abs_lt.1 h
      simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, Set.mem_sdiff, not_lt]
      rw [norm_sub_rev]
      exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    refine (measure_mono hsub).trans ?_
    rw [measure_sdiff ((Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall)
      Metric.isOpen_ball.nullMeasurableSet
      (by rw [Real.volume_pi_ball (ι := Fin d) _ hr]; exact ENNReal.ofReal_ne_top),
      Real.volume_pi_closedBall (ι := Fin d) _ (by linarith), Real.volume_pi_ball (ι := Fin d) _ hr, Fintype.card_fin,
      ← ENNReal.ofReal_sub _ (by positivity)]
  calc _ ≤ ∫⁻ u, (cube x n).indicator (fun _ ↦ ENNReal.ofReal
        ((2 * (t + 2 * s)) ^ d - (2 * (t - 2 * s)) ^ d)) u := by
        refine lintegral_mono fun u ↦ ?_
        by_cases hu : u ∈ cube x n
        · rw [Set.indicator_of_mem hu]; exact hslice u hu
        · rw [Set.indicator_of_notMem hu]
          have : Prod.mk u ⁻¹' dpairShell x n t s = ∅ := by
            ext u'; simp [dpairShell, hu]
          rw [this]; simp
    _ = _ := by rw [lintegral_indicator_const (measurableSet_cube x n), mul_comm]

end

end IntermittentField
