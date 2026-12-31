module

public import MatrixChaos.Frozen.Defs.IsExactDimensional
import MatrixChaos.Spectra.Addresses.Radii

/-! # Local dimensions from ball masses at triadic radii -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

/-- Two-sided bounds at triadic scales with arbitrarily small exponent error
give both local dimensions. The two radii may differ by a fixed dilation. -/
theorem localDims_eq_of_triadic_ball_bounds {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (x : X)
    {B : ℝ≥0} (hB : 0 < B) {s : ℝ} (hs : 0 < s)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((1 / 3 ^ n : ℝ) ^ (s + δ)) ≤ μ (Metric.ball x ((B : ℝ) / 3 ^ n)) ∧
      μ (Metric.ball x (1 / 3 ^ n)) ≤ ENNReal.ofReal ((1 / 3 ^ n : ℝ) ^ (s - δ))) :
    lowerLocalDim μ x = s ∧ upperLocalDim μ x = s := by
  have _ := hs
  have hpow (n : ℕ) (t : ℝ) :
      ENNReal.ofReal ((1 / 3 ^ n : ℝ) ^ t) = ENNReal.ofReal (1 / 3 ^ n) ^ t :=
    (ENNReal.ofReal_rpow_of_pos (by positivity)).symm
  simp only [hpow] at h
  have hu : upperLocalDim μ x ≤ s := le_of_forall_gt_imp_ge_of_dense fun z hz => by
    obtain ⟨t, hst, htz⟩ := EReal.exists_between_coe_real hz
    refine le_trans (Spectra.Addresses.upperLocalDim_le_of_scaled_triadic one_pos
      (NNReal.coe_pos.2 hB) ?_) htz.le
    filter_upwards [h (t - s) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hst))] with n hn
    simpa only [mul_one, add_sub_cancel] using hn.1
  have hl : s ≤ lowerLocalDim μ x := le_of_forall_lt_imp_le_of_dense fun z hz => by
    obtain ⟨t, hzt, hts⟩ := EReal.exists_between_coe_real hz
    refine hzt.le.trans (Spectra.Addresses.le_lowerLocalDim_of_triadic one_pos ?_)
    filter_upwards [h (s - t) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hts))] with n hn
    simpa only [sub_sub_cancel] using hn.2
  have hle : lowerLocalDim μ x ≤ upperLocalDim μ x := liminf_le_limsup
  exact ⟨le_antisymm (hle.trans hu) hl, le_antisymm hu (hl.trans hle)⟩

end MatrixChaos
