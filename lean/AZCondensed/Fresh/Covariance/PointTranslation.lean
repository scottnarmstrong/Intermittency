module

public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
public import Homogenization.Geometry.Translation
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Pointwise translation of the shrinking-average representative -/

public section

open MeasureTheory Homogenization Filter Set
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped Topology

namespace AZCondensed.Fresh.Covariance

/-- Translating an almost-everywhere identity translates its canonical
shrinking-average representative at every interior point. -/
theorem shrinkingAverageLimit_translate {d : ℕ} (z : Vec d) {U : Set (Vec d)}
    {u v : Vec d → ℝ} (h : ∀ᵐ y ∂volume.restrict (translateSet z U), v y = u (y - z))
    (hU : IsOpen (translateSet z U)) {x : Vec d} (hx : x ∈ translateSet z U) :
    shrinkingAverageLimit v x = shrinkingAverageLimit u (x - z) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  unfold shrinkingAverageLimit Filter.limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn
  let ρ := ((n : ℝ) + 1)⁻¹
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hsub : euclideanBall x ρ ⊆ translateSet z U :=
    (euclideanBall_subset_metricBall hρ).trans ((Metric.ball_subset_ball hn.le).trans hball)
  have heq : translateSet z (euclideanBall (x - z) ρ) = euclideanBall x ρ := by
    rw [euclideanBall_eq_translateSet_smul_unit_of_pos (x - z) hρ,
      translateSet_translateSet, sub_add_cancel,
      euclideanBall_eq_translateSet_smul_unit_of_pos x hρ]
  change average (μ := volume.restrict (euclideanBall x ρ)) v =
    average (μ := volume.restrict (euclideanBall (x - z) ρ)) u
  rw [average_congr (ae_restrict_of_ae_restrict_of_subset hsub h), ← heq, average_eq, average_eq]
  simp only [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [volume_translateSet_eq, setIntegral_comp_subRight_translateSet]

end AZCondensed.Fresh.Covariance
