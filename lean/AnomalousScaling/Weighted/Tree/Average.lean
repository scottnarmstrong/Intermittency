module

public import AnomalousScaling.Weighted.Defs.Decomposition

/-!
# Averaging the child factor estimates

The normalized counting average in `sections/08-weighted.tex:591–603`, with the
average of the child sizes absorbed in the window size.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- Average bounds on the conditional (p)-th roots over the children of a window. -/
theorem tree_average_child_condLExp_le {Ω J : Type*} {m g : MeasurableSpace Ω}
    {μ : @Measure Ω m} {p : ℝ} (hp : 0 < p) (s : Finset J)
    (F Ξ : J → Ω → ℝ≥0∞) (K Y : Ω → ℝ≥0∞) (t : ℝ≥0∞)
    (h : ∀ j ∈ s, ∀ᵐ ω ∂μ, μ⁻[F j | g] ω ^ (1 / p) ≤ K ω * Ξ j ω ^ (1 / p)) :
    ∀ᵐ ω ∂μ, ((∑ j ∈ s, μ⁻[F j | g] ω) / s.card) ^ (1 / p) ≤
      K ω * windowSize μ g p t Y s Ξ ω ^ (1 / p) := by
  filter_upwards [ae_all_iff.2 (fun j : s ↦ h j j.2)] with ω hj
  have H (j : J) (hs : j ∈ s) : μ⁻[F j | g] ω ≤ K ω ^ p * Ξ j ω := by
    have H := ENNReal.rpow_le_rpow (hj ⟨j, hs⟩) hp.le
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne'] using H
  have hsum : ∑ j ∈ s, μ⁻[F j | g] ω ≤ K ω ^ p * ∑ j ∈ s, Ξ j ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum H
  have havg : (∑ j ∈ s, μ⁻[F j | g] ω) / s.card ≤
      K ω ^ p * windowSize μ g p t Y s Ξ ω := by
    refine (ENNReal.div_le_div_right hsum _).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_right (le_max_right _ _) _
  have H := ENNReal.rpow_le_rpow havg (one_div_pos.mpr hp).le
  rw [one_div]
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, one_div,
    ENNReal.rpow_rpow_inv hp.ne'] at H

end AnomalousScaling.Weighted
