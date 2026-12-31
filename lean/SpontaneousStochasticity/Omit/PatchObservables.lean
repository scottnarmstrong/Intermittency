module

public import SpontaneousStochasticity.Interfaces.Energy
import Algsuperdiff.Section4.Support.NormalizedL2
import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurability of the spatial observables used in patch integration -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support Interfaces.Energy
open scoped ENNReal

/-- The spatial energy readout of a jointly measurable gradient is
measurable on the samples. No measurable choice of potentials is needed. -/
theorem omission_patch_energy_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (U : Set (Vec d)) [SFinite (volume.restrict U)] (ν σ : ℝ)
    {g : Ω → Vec d → Vec d} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun ω => blockNormalizedEnergy ν σ U (g ω)) := by
  let T := (HilbertVec.continuousLinearEquivVec d).symm
  have H : StronglyMeasurable (fun y : Ω × Vec d => ‖T (g y.1 y.2)‖ ^ (2 : ℕ)) :=
    (((T.continuous.measurable.comp hg).norm).pow_const _).stronglyMeasurable
  have H' := H.integral_prod_right' (ν := volume.restrict U)
  unfold Interfaces.Common.blockNormalizedEnergy normalizedL2On volumeAverage
  exact (Real.continuous_sqrt.measurable.comp (H'.measurable.const_mul _)).const_mul _

/-- The spatial test-weighted gradient pairing is a measurable scalar
whenever the two gradients are jointly measurable. -/
theorem omission_patch_pairing_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (U : Set (Vec d)) [SFinite (volume.restrict U)] (ν : ℝ)
    {g h : Ω → Vec d → Vec d} (hg : Measurable (Function.uncurry g)) (hh : Measurable (Function.uncurry h))
    {φ : Vec d → ℝ} (hφ : Measurable φ) :
    Measurable (fun ω => ν * volumeAverage U (fun x => φ x * vecDot (g ω x) (h ω x))) := by
  have hm : Measurable (fun y : Ω × Vec d => vecDot (g y.1 y.2) (h y.1 y.2)) := by
    unfold vecDot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hg).mul ((measurable_pi_apply i).comp hh)
  have he := ((hφ.comp measurable_snd).mul hm).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict U)
  unfold volumeAverage
  exact (he.measurable.const_mul _).const_mul _

/-- A spatial energy is independent of the chosen representative of its
gradient on the integration cube. -/
theorem omission_patch_energy_congr {d : ℕ} (U : Set (Vec d)) (ν σ : ℝ)
    {f g : Vec d → Vec d} (h : f =ᵐ[volume.restrict U] g) :
    blockNormalizedEnergy ν σ U f = blockNormalizedEnergy ν σ U g := by
  unfold Interfaces.Common.blockNormalizedEnergy normalizedL2On volumeAverage
  have H := integral_congr_ae (h.mono fun x hx => congrArg (fun v => ‖HilbertVec.ofVec v‖ ^ (2 : ℕ)) hx)
  exact congrArg (fun t : ℝ => Real.sqrt (ν / σ) * Real.sqrt ((volume U).toReal⁻¹ * t)) H

end SpontaneousStochasticity.Omit
