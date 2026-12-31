module

public import AnomalousScaling.TwoLevel.Defs.Partition
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepEvenBoundBox

/-!
# Oscillations of differences in the remainder chains

The bounds for the oscillations of `w = u - v` and of the differences
of the affine-data remainders in AZ 09:554 follow by the triangle
inequality, first in each clipped cube and then in its spatial average.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg normalizedL2On_add_le
  normalizedL2On_neg)
open Algsuperdiff.Section4.Provider.ExcessDecay (normalizedL2On_mono_of_abs_le)

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoRem_cubeOscillation_sub_le {V : Set (Vec d)} (l : ℤ)
    {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict V)) (hg : MemLp g 2 (volume.restrict V))
    [IsFiniteMeasure (volume.restrict V)] :
    cubeOscillation V l (f - g) ≤ cubeOscillation V l f + cubeOscillation V l g := by
  have havg : volumeAverage V (f - g) = volumeAverage V f - volumeAverage V g := by
    unfold volumeAverage
    simp only [Pi.sub_apply, integral_sub (hf.integrable one_le_two) (hg.integrable one_le_two), mul_sub]
  have h : (fun x ↦ (f - g) x - volumeAverage V (f - g)) =
      (fun x ↦ f x - volumeAverage V f) + (fun x ↦ -(g x - volumeAverage V g)) := by
    funext x
    rw [havg]
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  unfold cubeOscillation
  rw [h, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((normalizedL2On_add_le
    (hf.sub (memLp_const (volumeAverage V f)))
    ((hg.sub (memLp_const (volumeAverage V g))).neg)).trans_eq ?_)
    (zpow_nonneg three_pos.le _)
  change normalizedL2On V (fun x ↦ f x - volumeAverage V f) +
      normalizedL2On V (fun x ↦ -(g x - volumeAverage V g)) = _
  rw [normalizedL2On_neg]

/-- The averaged oscillation in a domain cube is subadditive under a difference. -/
theorem twoRem_averagedOscillation_sub_le {z : Vec d} {m l : ℤ} {V : Set (Vec d)}
    (hV : MeasurableSet V) (hVΞ : V ⊆ cube z m) {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube z m))) (hg : MemLp g 2 (volume.restrict (cube z m))) :
    averagedOscillation z m l (f - g) V ≤ averagedOscillation z m l f V +
      averagedOscillation z m l g V := by
  let μ := volume.restrict (cube z m)
  let f' := hf.aemeasurable.mk f
  let g' := hg.aemeasurable.mk g
  have hfa : f =ᵐ[μ] f' := hf.aemeasurable.ae_eq_mk
  have hga : g =ᵐ[μ] g' := hg.aemeasurable.ae_eq_mk
  have hf' := hf.ae_eq hfa
  have hg' := hg.ae_eq hga
  have hdef (φ : Vec d → ℝ) :
      averagedOscillation z m l φ V = normalizedL2On V (chainOsc z m φ l) := rfl
  simp only [hdef, chain_osc_congr hfa, chain_osc_congr hga, chain_osc_congr (hfa.sub hga)]
  have hfm : MemLp (chainOsc z m f' l) 2 (volume.restrict V) :=
    (memLp_two_iff_integrable_sq
      (chain_measurable_osc z m l hf.aemeasurable.measurable_mk).aestronglyMeasurable).2
      (chain_integrable_osc_sq hV hVΞ l hf.aemeasurable.measurable_mk hf')
  have hgm : MemLp (chainOsc z m g' l) 2 (volume.restrict V) :=
    (memLp_two_iff_integrable_sq
      (chain_measurable_osc z m l hg.aemeasurable.measurable_mk).aestronglyMeasurable).2
      (chain_integrable_osc_sq hV hVΞ l hg.aemeasurable.measurable_mk hg')
  have hsub := chain_integrable_osc_sq hV hVΞ l
    (hf.aemeasurable.measurable_mk.sub hg.aemeasurable.measurable_mk) (hf'.sub hg')
  refine (normalizedL2On_mono_of_abs_le hV hsub (hfm.add hgm).integrable_sq ?_).trans
    (normalizedL2On_add_le hfm hgm)
  intro x _
  have hfin : IsFiniteMeasure (volume.restrict (cube x l ∩ cube z m)) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (cube_isDomain z m).2.1.measure_lt_top.ne
      (measure_mono Set.inter_subset_right))
  have hfV : MemLp f' 2 (volume.restrict (cube x l ∩ cube z m)) := hf'.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hgV : MemLp g' 2 (volume.restrict (cube x l ∩ cube z m)) := hg'.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  rw [abs_of_nonneg (chainOsc_nonneg _ _ _ _ _)]
  exact twoRem_cubeOscillation_sub_le (min l m) hfV hgV

end AnomalousScaling.TwoLevel
