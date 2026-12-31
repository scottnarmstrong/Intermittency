module

public import SpontaneousStochasticity.Gaussian.Field.SheetLimit
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Local energy of the Gaussian sheet

The energy uses the joint box limits of the ordered (unskewed) matrix entries.
The integer radius contains every translate of the profile support used on the
open unit cube.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization MeasureTheory

/-- Integer radius used to control the smoothing on the open unit cube. -/
@[expose] def gaussianTailRadius (d : ℕ) : ℕ := d + 1

/-- The box energy summed over all ordered matrix entries. -/
@[expose] noncomputable def gaussianSheetEnergy (d : ℕ)
    (ω : GaussianNoiseIndex d → ℝ) : ℝ :=
  ∑ p : Fin d × Fin d, ‖gaussianSheetBoxLimit (gaussianTailRadius d) p.1 p.2 ω‖ ^ 2

theorem measurable_gaussianSheetEnergy (d : ℕ) :
    Measurable (gaussianSheetEnergy d) :=
  Finset.measurable_sum _ fun p _ =>
    (measurable_gaussianSheetBoxLimit (gaussianTailRadius d) p.1 p.2).norm.pow_const 2

theorem gaussianSheetEnergy_nonneg (d : ℕ) (ω : GaussianNoiseIndex d → ℝ) :
    0 ≤ gaussianSheetEnergy d ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_gaussianSheetBoxLimit_le_sqrt_energy {d : ℕ} (i k : Fin d)
    (ω : GaussianNoiseIndex d → ℝ) :
    ‖gaussianSheetBoxLimit (gaussianTailRadius d) i k ω‖ ≤
      Real.sqrt (gaussianSheetEnergy d ω) := by
  apply (Real.le_sqrt (norm_nonneg _) (gaussianSheetEnergy_nonneg d ω)).2
  let f : Fin d × Fin d → ℝ := fun p =>
    ‖gaussianSheetBoxLimit (gaussianTailRadius d) p.1 p.2 ω‖ ^ 2
  change f (i, k) ≤ ∑ p, f p
  exact Finset.single_le_sum (f := f) (fun p _ => sq_nonneg
    ‖gaussianSheetBoxLimit (gaussianTailRadius d) p.1 p.2 ω‖) (Finset.mem_univ (i, k))

/-- The exponential coefficient dictated by the box mass and a uniform variance bound. -/
@[expose] noncomputable def gaussianSheetEnergyRate (d : ℕ) : ℝ :=
  (4 * (volume : Measure (Vec d)).real (gaussianSheetBox d (gaussianTailRadius d)) *
    (gaussianTailRadius d : ℝ) ^ d)⁻¹

theorem gaussianSheetEnergyRate_pos (d : ℕ) : 0 < gaussianSheetEnergyRate d := by
  have hR : (0 : ℝ) < gaussianTailRadius d := by
    exact_mod_cast Nat.succ_pos d
  have hm : 0 < (volume : Measure (Vec d)).real (gaussianSheetBox d (gaussianTailRadius d)) := by
    apply ENNReal.toReal_pos ?_ measure_closedBall_lt_top.ne
    exact (Metric.measure_closedBall_pos volume (0 : Vec d) hR).ne'
  unfold gaussianSheetEnergyRate
  positivity

end SpontaneousStochasticity.Gaussian
