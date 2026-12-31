module

public import AZCondensed.Prelim.Cubes.Geometry
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import Algsuperdiff.Section4.Provider.ExcessDecay.QuasiMonotone
import Algsuperdiff.Section4.Provider.ExcessDecay.MeanControlReduction
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment

/-! # Comparison of excesses, oscillations and means on nested cubes

Adapted from `AnomalousScaling/TwoLevel/Defs/Pythagoras.lean`. The normalized norms and the mean
comparison are supplied by ABK's library. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AZCondensed.Prelim

variable {d : ℕ}

private theorem cube_volume_ratio_sqrt (z y : Vec d) (i j : ℤ) :
    Real.sqrt ((volume (cube z i)).toReal / (volume (cube y j)).toReal) =
      (3 : ℝ) ^ ((d : ℝ) * ((i : ℝ) - j) / 2) := by
  rw [volume_cube_toReal, volume_cube_toReal, ← div_pow, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_intCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  push_cast
  ring

private theorem scale_volume_factor (d : ℕ) (i j : ℤ) :
    (3 : ℝ) ^ (-j) * (3 : ℝ) ^ ((d : ℝ) * ((i : ℝ) - j) / 2) =
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((i : ℝ) - j)) * (3 : ℝ) ^ (-i) := by
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
  congr 1
  push_cast
  ring

/-- Equation (3.33). The excess, oscillation and displacement of the mean on a subcube are
controlled by the corresponding quantities on the larger cube. -/
theorem cube_local_volume_comparison (z y : Vec d) (i j : ℤ)
    (hsub : cube y j ⊆ cube z i) (F : Vec d → ℝ)
    (hF : MemLp F 2 (volume.restrict (cube z i))) :
    affineExcessScaled j (cube y j) F ≤
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((i : ℝ) - j)) * affineExcessScaled i (cube z i) F ∧
    oscillationScaled j (cube y j) F ≤
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((i : ℝ) - j)) * oscillationScaled i (cube z i) F ∧
    |volumeAverage (cube y j) F - volumeAverage (cube z i) F| ≤
      (3 : ℝ) ^ ((d : ℝ) * ((i : ℝ) - j) / 2) * (3 : ℝ) ^ i *
        oscillationScaled i (cube z i) F := by
  let U := cube z i
  let V := cube y j
  have hU : 0 < (volume U).toReal := by rw [volume_cube_toReal]; positivity
  have hV : 0 < (volume V).toReal := by rw [volume_cube_toReal]; positivity
  have hUtop : volume U ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hU).2.ne
  have hVtop : volume V ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hV).2.ne
  have hUm : MeasurableSet U := by
    change MeasurableSet (cube z i)
    rw [cube_eq_axisCube]
    exact measurableSet_axisCube _ _
  have hVm : MeasurableSet V := by
    change MeasurableSet (cube y j)
    rw [cube_eq_axisCube]
    exact measurableSet_axisCube _ _
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUtop
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVtop
  have hFV : MemLp F 2 (volume.restrict V) :=
    hF.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hside : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
  have haff (c : ℝ) (g : Vec d) : MemLp (affineEval c g) 2 (volume.restrict U) :=
    memLp_affineEval_of_sandwich hside hUm (cube_eq_axisCube z i).le c g
  have hres : MemLp (fun x ↦ F x - volumeAverage U F) 2 (volume.restrict U) :=
    hF.sub (memLp_const _)
  have hresV := hres.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hratio : Real.sqrt ((volume U).toReal / (volume V).toReal) =
      (3 : ℝ) ^ ((d : ℝ) * ((i : ℝ) - j) / 2) := cube_volume_ratio_sqrt z y i j
  have hscale (A B : ℝ) (h : A ≤ Real.sqrt ((volume U).toReal / (volume V).toReal) * B) :
      (3 : ℝ) ^ (-j) * A ≤
        (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((i : ℝ) - j)) * ((3 : ℝ) ^ (-i) * B) := by
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [hratio, ← mul_assoc, scale_volume_factor, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · exact hscale _ _ (affineExcessRaw_le_of_subset hsub hU hV
      fun c g ↦ (hF.sub (haff c g)).integrable_sq)
  · apply hscale
    refine (normalizedL2On_sub_average_le_sub_const (ENNReal.toReal_pos_iff.1 hV).1
      hVtop (hFV.integrable one_le_two) hFV.integrable_sq (volumeAverage U F)).trans ?_
    exact normalizedL2On_le_of_subset hsub hU hV hres.integrable_sq
  · have h := abs_volumeAverage_sub_windowAverage_le hVm hsub hU hV hVtop
      (hFV.integrable one_le_two) hresV.integrable_sq hres.integrable_sq
    rw [hratio] at h
    refine h.trans_eq ?_
    rw [oscillationScaled, ← mul_assoc, mul_assoc ((3 : ℝ) ^ ((d : ℝ) * ((i : ℝ) - j) / 2)),
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]

end AZCondensed.Prelim
