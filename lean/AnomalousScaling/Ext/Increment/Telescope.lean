module

public import AnomalousScaling.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.AffineExcess
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.CubeMoments
import Algsuperdiff.Section4.Provider.ExcessDecay.MeanControlReduction
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Telescoping triadic averages

AZ, Section 14, lines 169–173. Averaging an affine approximant over a centered cube preserves its
value at the center.
-/

public section

open MeasureTheory Homogenization Filter Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Topology

namespace AnomalousScaling

open TwoLevel

variable {d : ℕ}

private theorem inc_average_affine (x : Vec d) (i : ℤ) (c : ℝ) (g : Vec d) :
    volumeAverage (cube x i) (affineEval c g) = affineEval c g x := by
  let L : ℝ := 3 ^ i
  let z : Vec d := fun k ↦ x k - L / 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : cube x i = axisCube z L := by
    rw [chain_cube_eq_pi, axisCube]
    congr 1
    funext k
    dsimp only [z, L]
    congr 1
    ring
  have hz : axisCubeCenter z L = x := by
    ext k
    change x k - L / 2 + L / 2 = x k
    ring
  rw [hU, volumeAverage_axisCube_affineEval _ hL, hz]

/-- Comparison with an affine approximant on any larger cube containing
the averaging cube. -/
theorem inc_average_sub_affine_le {x y : Vec d} {i j : ℤ}
    (hsub : cube x i ⊆ cube y j) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cube y j))) {c : ℝ} {g : Vec d} :
    |volumeAverage (cube x i) F - affineEval c g x| ≤
      Real.sqrt (((3 : ℝ) ^ (j - i)) ^ d) * affineDistOn (cube y j) F c g := by
  have hU := isBox_cube y j
  have hV := isBox_cube x i
  have : IsFiniteMeasure (volume.restrict (cube x i)) :=
    isFiniteMeasure_restrict.2 hV.isBounded.measure_lt_top.ne
  have hA : MemLp (affineEval c g) 2 (volume.restrict (cube y j)) := by
    obtain ⟨B, hB⟩ := hU.isBounded.isCompact_closure.exists_bound_of_continuousOn
      (continuous_affineEval c g).continuousOn
    have : IsFiniteMeasure (volume.restrict (cube y j)) :=
      isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
    exact MemLp.of_bound (continuous_affineEval c g).aestronglyMeasurable B
      (ae_restrict_of_forall_mem hU.measurableSet fun z hz ↦ hB z (subset_closure hz))
  have hr := Measure.restrict_mono (μ := volume) hsub le_rfl
  have hG := hF.sub hA
  have hG' := hG.mono_measure hr
  rw [← inc_average_affine x i c g,
    ← volumeAverage_sub_eq ((hF.mono_measure hr).integrable one_le_two)
      ((hA.mono_measure hr).integrable one_le_two)]
  refine (abs_volumeAverage_le_normalizedL2On hV.measurableSet hV.volume_toReal_pos
    (hG'.integrable one_le_two) hG'.integrable_sq).trans ?_
  have h := normalizedL2On_le_of_subset hsub hU.volume_toReal_pos hV.volume_toReal_pos
    hG.integrable_sq
  rw [chain_volume_cube, chain_volume_cube, ← div_pow, ← zpow_sub₀ three_ne_zero] at h
  exact h

/-- Adjacent centered averages differ by at most a fixed multiple of the
unnormalized affine excess on the larger cube. -/
theorem inc_average_sub_parent_le (x : Vec d) (i : ℤ) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cube x (i + 1)))) :
    |volumeAverage (cube x i) F - volumeAverage (cube x (i + 1)) F| ≤
      (Real.sqrt ((3 : ℝ) ^ d) + 1) * affineExcessRaw (cube x (i + 1)) F := by
  obtain ⟨c, hfit⟩ := affineMinimizer_toLp (isBox_cube x (i + 1)).affineDomain hF
  let g := affineSlope (cube x (i + 1)) (isBox_cube x (i + 1)).affineDomain (hF.toLp F)
  have h1 := inc_average_sub_affine_le (g := g) (c := c) (compare_cube_mono x (by omega : i ≤ i + 1)) hF
  have h2 := inc_average_sub_affine_le (g := g) (c := c)
    (Set.Subset.rfl (s := cube x (i + 1))) hF
  have hfit' : affineDistOn (cube x (i + 1)) F c g = affineExcessRaw (cube x (i + 1)) F := hfit
  rw [add_sub_cancel_left, zpow_one, hfit'] at h1
  rw [sub_self, zpow_zero, one_pow, Real.sqrt_one, one_mul, hfit'] at h2
  rw [abs_sub_comm] at h2
  rw [add_mul, one_mul]
  exact (abs_sub_le _ (affineEval c g x) _).trans (add_le_add h1 h2)

/-- Minkowski's inequality for successive differences, followed by Fatou's
lemma for their almost-sure limit. -/
theorem inc_eLpNorm_telescope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {A : ℕ → Ω → ℝ} {F : Ω → ℝ}
    (hA : ∀ k, AEStronglyMeasurable (A k) μ)
    (hF : AEStronglyMeasurable F μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ A k ω) atTop (𝓝 (F ω))) :
    eLpNorm (F - A 0) q μ ≤ ∑' k, eLpNorm (A (k + 1) - A k) q μ := by
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ (hA k).sub (hA 0))
    (F - A 0) (hF.sub (hA 0)) (hlim.mono fun ω h ↦ h.sub tendsto_const_nhds)).trans ?_
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  refine Eventually.of_forall fun k ↦ ?_
  rw [← Finset.sum_range_sub (fun k ↦ A k) k]
  exact (eLpNorm_sum_le hq).trans (ENNReal.sum_le_tsum _)

end AnomalousScaling
