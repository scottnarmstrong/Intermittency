module

public import SpontaneousStochasticity.Ergodic.SpatialAverage
public import SpontaneousStochasticity.Ergodic.Triadic
public import Mathlib.Topology.Algebra.Support
import SpontaneousStochasticity.Ergodic.Weighted
import SpontaneousStochasticity.Ergodic.LatticeCells
import Homogenization.Geometry.OriginCubeBoundaryPush
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # The almost-sure weighted ergodic limit of Appendix A -/

public section

namespace SpontaneousStochasticity.Ergodic

open Filter Homogenization MeasureTheory Set
open scoped Pointwise Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {τ : (Fin d → ℤ) → Ω → Ω}

private theorem integrableOn_dilate_comp {E : Type*} [NormedAddCommGroup E]
    {f : Vec d → E} {U : Set (Vec d)} (hU : MeasurableSet U) {R : ℝ} (hR : R ≠ 0)
    (hf : IntegrableOn f (R • U)) : IntegrableOn (fun x => f (R • x)) U := by
  have hm : MeasurableSet (R • U) :=
    ((Homeomorph.smul (Units.mk0 R hR)).toMeasurableEquiv.measurableEmbedding.measurableSet_image).2 hU
  have h := (hf.integrable_indicator hm).comp_smul hR
  apply (integrable_indicator_iff hU).mp
  convert h using 1
  funext x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem ((smul_mem_smul_set_iff₀ hR U x).2 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun hy => hx ((smul_mem_smul_set_iff₀ hR U x).1 hy))]

/-- The absolute integral on the unit cube and the integrals on each
triadic cell converge on one event for the fixed stationary field. -/
theorem ae_stationary_triadic_cell_limits
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ z, (τ z) ⁻¹' s =ᵐ[μ] s) →
      EventuallyEmptyOrUniv s (ae μ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {f : Ω → Vec d → E} (hf : StronglyMeasurable (Function.uncurry f))
    (hs : IsLatticeStationary τ f)
    (hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (openCube (0 : Vec d) 1)))) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun R : ℝ => ∫ x in openCube (0 : Vec d) 1, ‖f ω (R • x)‖) atTop
        (𝓝 (stationaryMean μ fun ω x => ‖f ω x‖)) ∧
      ∀ Q : TriadicCube d, Tendsto (fun R : ℝ => ∫ x in openCubeSet Q, f ω (R • x))
        atTop (𝓝 (volume.real (openCubeSet Q) • stationaryMean μ f)) := by
  let Q₀ := originCube d 0
  have hunit := triadic_openUnitCube_eq d
  have ho : IsOpen (openCube (0 : Vec d) 1) := hunit ▸ isOpen_openCubeSet Q₀
  have hb : Bornology.IsBounded (openCube (0 : Vec d) 1) := hunit ▸ isBounded_openCubeSet Q₀
  have hvol : volume.real (openCube (0 : Vec d) 1) = 1 := by
    rw [← hunit, Measure.real, volume_openCubeSet_toReal, cubeVolume,
      cubeScaleFactor_originCube, zpow_zero, one_pow]
  have hM : ∀ᵐ ω ∂μ,
      Tendsto (fun R : ℝ => ∫ x in openCube (0 : Vec d) 1, ‖f ω (R • x)‖) atTop
        (𝓝 (stationaryMean μ fun ω x => ‖f ω x‖)) := by
    simpa only [hvol, one_smul] using ae_tendsto_stationary_rescaledIntegral hτ hadd herg
      (f := fun ω x => ‖f ω x‖) hf.norm
      (fun ω x z => congrArg norm (hs ω x z)) hi.norm ho hb
  have hcell (Q : TriadicCube d) := ae_tendsto_stationary_rescaledIntegral hτ hadd herg
    hf hs hi (isOpen_openCubeSet Q) (isBounded_openCubeSet Q)
  exact ae_triadic_cell_limits hM hcell

/-- Appendix A, (A.10). The almost-sure quantifier precedes the choice of a
compactly supported continuous weight in the unit cube. -/
theorem ae_tendsto_stationary_weighted
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ z, (τ z) ⁻¹' s =ᵐ[μ] s) →
      EventuallyEmptyOrUniv s (ae μ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {f : Ω → Vec d → E} (hf : StronglyMeasurable (Function.uncurry f))
    (hs : IsLatticeStationary τ f)
    (hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (openCube (0 : Vec d) 1)))) :
    ∀ᵐ ω ∂μ, ∀ w : Vec d → ℝ, Continuous w → HasCompactSupport w →
      tsupport w ⊆ openCube (0 : Vec d) 1 →
      Tendsto (fun R : ℝ => ∫ x in openCube (0 : Vec d) 1, w x • f ω (R • x)) atTop
        (𝓝 ((∫ x in openCube (0 : Vec d) 1, w x) • stationaryMean μ f)) := by
  have hunit := triadic_openUnitCube_eq d
  have ho : IsOpen (openCube (0 : Vec d) 1) := hunit ▸ isOpen_openCubeSet (originCube d 0)
  have hb : Bornology.IsBounded (openCube (0 : Vec d) 1) :=
    hunit ▸ isBounded_openCubeSet (originCube d 0)
  have he := ae_stationary_triadic_cell_limits hτ hadd herg hf hs hi
  filter_upwards [he, ae_integrableOn_bounded_stationary hτ hs hi] with ω hω hloc
  intro w hw hc _
  apply tendsto_weighted_of_triadic_cell_limits _ hω.1 hω.2 hw
    (hc.uniformContinuous_of_continuous hw)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact integrableOn_dilate_comp ho.measurableSet hR.ne' (hloc _ (hb.smul₀ R))

end SpontaneousStochasticity.Ergodic
