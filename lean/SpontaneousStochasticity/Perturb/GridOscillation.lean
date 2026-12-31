module

public import SpontaneousStochasticity.Classical.CampanatoAverages
import Algsuperdiff.Section4.Provider.Regularity.StepSevenEndEmbedding

/-! # Volume comparison for oscillations and means on the perturbation grids -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set
open SpontaneousStochasticity.Classical
open Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

variable {d : ℕ}

/-- The exact volume ratio for nested triadic-scale cubes, raised to one half. -/
theorem perturb_cube_volume_ratio (x y : Vec d) (a b : ℤ) :
    Real.sqrt ((volume (openCube y (3 ^ b))).toReal / (volume (openCube x (3 ^ a))).toReal) =
      (3 : ℝ) ^ ((d : ℝ) / 2 * ((b : ℝ) - (a : ℝ))) := by
  rw [volume_openCube_side x (by positivity), volume_openCube_side y (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ← div_pow, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Int.cast_sub]
  congr 1
  ring

/-- Restricting the centered normalized (L^2) oscillation incurs exactly
the square root of the volume ratio. -/
theorem perturb_cube_oscillation_restrict {x y : Vec d} {a b : ℤ}
    (hsub : openCube x ((3 : ℝ) ^ a) ⊆ openCube y ((3 : ℝ) ^ b))
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (openCube y ((3 : ℝ) ^ b)))) :
    normalizedCubeOscillation (openCube x ((3 : ℝ) ^ a)) u ≤
      (3 : ℝ) ^ ((d : ℝ) / 2 * ((b : ℝ) - (a : ℝ))) *
        normalizedCubeOscillation (openCube y ((3 : ℝ) ^ b)) u := by
  let Q := openCube x ((3 : ℝ) ^ a)
  let U := openCube y ((3 : ℝ) ^ b)
  have hQm : MeasurableSet Q := by
    change MeasurableSet (openCube x ((3 : ℝ) ^ a))
    rw [openCube_eq_supBall x (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hQvol := volume_openCube_side x (show (0 : ℝ) < 3 ^ a by positivity)
  have hUvol := volume_openCube_side y (show (0 : ℝ) < 3 ^ b by positivity)
  have hQpos : 0 < (volume Q).toReal := by
    change 0 < (volume (openCube x ((3 : ℝ) ^ a))).toReal
    rw [hQvol, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hUpos : 0 < (volume U).toReal := by
    change 0 < (volume (openCube y ((3 : ℝ) ^ b))).toReal
    rw [hUvol, ENNReal.toReal_ofReal (by positivity)]
    positivity
  let : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hUvol.trans_lt ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure (volume.restrict (openCube x ((3 : ℝ) ^ a))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hQvol.trans_lt ENNReal.ofReal_lt_top⟩
  have huQ : MemLp u 2 (volume.restrict (openCube x ((3 : ℝ) ^ a))) := hu.mono_measure (Measure.restrict_mono hsub le_rfl)
  have huC : MemLp (fun x => u x - volumeAverage U u) 2 (volume.restrict U) :=
    hu.sub (memLp_const _)
  have h := normalizedL2On_sub_average_le_of_subset hsub hQm hQpos
    (hQvol.trans_ne ENNReal.ofReal_ne_top) hUpos (huQ.integrable one_le_two) huQ.integrable_sq
    huC.integrable_sq
  rwa [perturb_cube_volume_ratio] at h

/-- The same volume ratio controls the change of mean between the two cubes. -/
theorem perturb_cube_mean_restrict {x y : Vec d} {a b : ℤ}
    (hsub : openCube x ((3 : ℝ) ^ a) ⊆ openCube y ((3 : ℝ) ^ b))
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (openCube y ((3 : ℝ) ^ b)))) :
    |volumeAverage (openCube x ((3 : ℝ) ^ a)) u - volumeAverage (openCube y ((3 : ℝ) ^ b)) u| ≤
      (3 : ℝ) ^ ((d : ℝ) / 2 * ((b : ℝ) - (a : ℝ))) *
        normalizedCubeOscillation (openCube y ((3 : ℝ) ^ b)) u := by
  have hXm : MeasurableSet (openCube x ((3 : ℝ) ^ a)) := by
    rw [openCube_eq_supBall x (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hXvol := volume_openCube_side x (show (0 : ℝ) < 3 ^ a by positivity)
  have hYvol := volume_openCube_side y (show (0 : ℝ) < 3 ^ b by positivity)
  have hXpos : 0 < (volume (openCube x ((3 : ℝ) ^ a))).toReal := by
    rw [hXvol, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hYpos : 0 < (volume (openCube y ((3 : ℝ) ^ b))).toReal := by
    rw [hYvol, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have h := campanato_mean_sub_le hXm hsub (hXvol.trans_ne ENNReal.ofReal_ne_top)
    (hYvol.trans_ne ENNReal.ofReal_ne_top) hXpos hYpos hu
  rwa [Real.dist_eq, perturb_cube_volume_ratio] at h

end SpontaneousStochasticity.Perturb
