module

public import SpontaneousStochasticity.Ergodic.ShellStationarity
public import SpontaneousStochasticity.Ergodic.WeightedLimit

/-! # Appendix A ergodic limits on the canonical shell sequence space -/

public section

namespace SpontaneousStochasticity.Ergodic

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory
open scoped ENNReal Pointwise Topology

variable {d N : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {f : ShellSequence d → Vec d → Vec N}

/-- Product integrability is the finite absolute first moment of the
unit-cell integral. -/
theorem shell_integrable_iff_cell_absolute_moment (hf : Measurable (Function.uncurry f)) :
    Integrable (Function.uncurry f) (P.toMeasure.prod (volume.restrict (openCube (0 : Vec d) 1))) ↔
      (∫⁻ ω, (∫⁻ x in openCube (0 : Vec d) 1, ‖f ω x‖ₑ) ∂P.toMeasure) < ∞ := by
  rw [← lintegral_prod (fun p => ‖f p.1 p.2‖ₑ) hf.enorm.aemeasurable]
  exact ⟨Integrable.hasFiniteIntegral, fun h => ⟨hf.stronglyMeasurable.aestronglyMeasurable, h⟩⟩

/-- The spatial ergodic limit for the canonical lattice action, with the
ergodicity assumption of Appendix A. -/
theorem ae_tendsto_shell_spatialAverage (hP : ShellLaw d gamma cstar P)
    (herg : ∀ s : Set (ShellSequence d), MeasurableSet s →
      (∀ z : Fin d → ℤ, (ShellField.translateSequence (latticeCast z)) ⁻¹' s =ᵐ[P.toMeasure] s) →
      EventuallyEmptyOrUniv s (ae P.toMeasure))
    (hf : Measurable (Function.uncurry f))
    (hs : IsLatticeStationary (fun z => ShellField.translateSequence (latticeCast z)) f)
    (hi : Integrable (Function.uncurry f)
      (P.toMeasure.prod (volume.restrict (openCube (0 : Vec d) 1))))
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUn : U.Nonempty) :
    ∀ᵐ ω ∂P.toMeasure, Tendsto (fun R : ℝ => (volume.real (R • U))⁻¹ • ∫ x in R • U, f ω x)
      atTop (𝓝 (stationaryMean P.toMeasure f)) :=
  ae_tendsto_stationary_spatialAverage
    (fun z => shellLaw_measurePreserving_translate hP (latticeCast z))
    shellLattice_translate_add herg hf.stronglyMeasurable hs hi hU hUb hUn

/-- The weighted limit on one event for all weights in the open unit cube. -/
theorem ae_tendsto_shell_weighted (hP : ShellLaw d gamma cstar P)
    (herg : ∀ s : Set (ShellSequence d), MeasurableSet s →
      (∀ z : Fin d → ℤ, (ShellField.translateSequence (latticeCast z)) ⁻¹' s =ᵐ[P.toMeasure] s) →
      EventuallyEmptyOrUniv s (ae P.toMeasure))
    (hf : Measurable (Function.uncurry f))
    (hs : IsLatticeStationary (fun z => ShellField.translateSequence (latticeCast z)) f)
    (hi : Integrable (Function.uncurry f)
      (P.toMeasure.prod (volume.restrict (openCube (0 : Vec d) 1)))) :
    ∀ᵐ ω ∂P.toMeasure, ∀ w : Vec d → ℝ, Continuous w → HasCompactSupport w →
      tsupport w ⊆ openCube (0 : Vec d) 1 →
      Tendsto (fun R : ℝ => ∫ x in openCube (0 : Vec d) 1, w x • f ω (R • x)) atTop
        (𝓝 ((∫ x in openCube (0 : Vec d) 1, w x) • stationaryMean P.toMeasure f)) :=
  ae_tendsto_stationary_weighted
    (fun z => shellLaw_measurePreserving_translate hP (latticeCast z))
    shellLattice_translate_add herg hf.stronglyMeasurable hs hi

end SpontaneousStochasticity.Ergodic
