module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Dominated convergence in `L²`

A sequence that is dominated by an `L²` function and is eventually zero at almost every point tends to
zero in `L²`. Used by `srh10_mem` (`sections/10-second.tex:89`).
-/

public section

open MeasureTheory Filter

namespace IntermittentField

/-- **Dominated convergence to `0` in `L²`.** -/
theorem srh10_tendsto_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    (hF : MemLp F 2 μ) {f : ℕ → α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ |F x|) (h0 : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = 0) :
    Tendsto (fun n ↦ eLpNorm (f n) 2 μ) atTop (nhds 0) := by
  have e (g : α → ℝ) (hg : AEStronglyMeasurable g μ) :
      eLpNorm g 2 μ = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
    norm_num
  have hfin : ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    intro h
    have := hF.eLpNorm_ne_top
    rw [e F hF.aestronglyMeasurable, h] at this
    exact this (ENNReal.top_rpow_of_pos (by norm_num))
  have hlim : Tendsto (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ^ (2 : ℝ) ∂μ) atTop (nhds 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n x ↦ ‖f n x‖ₑ ^ (2 : ℝ)) (f := fun _ ↦ 0) (fun x ↦ ‖F x‖ₑ ^ (2 : ℝ))
      (fun n ↦ ((hf n).enorm.pow_const _ )) (fun n ↦ ?_) hfin ?_
    · simpa using this
    · filter_upwards [hb n] with x hx
      gcongr
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
      exact_mod_cast (by simpa using hx : ‖f n x‖ ≤ ‖F x‖)
    · filter_upwards [h0] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      simp [hn]
  simp_rw [e _ (hf _)]
  have h2 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  exact h2
end IntermittentField
