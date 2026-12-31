module

public import Homogenization.CoarseGraining.Definitions
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import SpontaneousStochasticity.Omit.BoxShift
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Moving averages depend only on the potential class -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

/-- On each moving box contained in the larger domain, changing an
almost everywhere representative leaves its physical box average fixed. -/
theorem omission_moving_value_congr {d : ℕ} {U : Set (Vec d)} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict U] g) (x : Vec d) (r : ℝ)
    (hx : openCube x r ⊆ U) :
    volumeAverage (openCube x r) f = volumeAverage (openCube x r) g := by
  unfold volumeAverage
  rw [integral_congr_ae (h.filter_mono (ae_mono (Measure.restrict_mono hx le_rfl)))]

/-- Passing to a measurable representative on the padded domain
preserves the moving-average error on the observation domain. -/
theorem omission_moving_error_congr {d : ℕ} {W U : Set (Vec d)} {f g : Vec d → ℝ}
    (hW : MeasurableSet W) (hWU : W ⊆ U)
    (h : f =ᵐ[volume.restrict U] g) (r : ℝ)
    (hfit : ∀ x ∈ W, openCube x r ⊆ U) :
    (fun x => f x - volumeAverage (openCube x r) f) =ᵐ[volume.restrict W]
      fun x => g x - volumeAverage (openCube x r) g := by
  filter_upwards [h.filter_mono (ae_mono (Measure.restrict_mono hWU le_rfl)),
    ae_restrict_mem hW] with x hx hmem
  rw [hx, omission_moving_value_congr h x r (hfit x hmem)]

/-- MemLp and the normalized deviation from the mean are invariant
when the potential is replaced by an almost everywhere representative. -/
theorem omission_centered_value_congr {d : ℕ} {U : Set (Vec d)} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict U] g) :
    (fun x => f x - volumeAverage U f) =ᵐ[volume.restrict U]
      fun x => g x - volumeAverage U g := by
  have he : volumeAverage U f = volumeAverage U g := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  exact h.mono fun x hx => congrArg₂ (· - ·) hx he

end SpontaneousStochasticity.Omit
