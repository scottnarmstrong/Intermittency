module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.IdentDistrib
public import Homogenization.Geometry.Translation

/-! # The cell expectation of a lattice-stationary field -/

public section

namespace SpontaneousStochasticity.Ergodic

open Homogenization MeasureTheory ProbabilityTheory

variable {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The embedding of the integer lattice into physical space. -/
@[expose] def latticeCast (z : Fin d → ℤ) : Vec d := fun i => z i

/-- Pointwise stationarity for translations by integer vectors. -/
@[expose] def IsLatticeStationary (τ : (Fin d → ℤ) → Ω → Ω)
    (f : Ω → Vec d → E) : Prop :=
  ∀ ω x z, f ω (x + latticeCast z) = f (τ z ω) x

/-- The integral over the centered unit cell. -/
@[expose] noncomputable def unitCellIntegral (f : Ω → Vec d → E) (ω : Ω) : E :=
  ∫ x in openCube (0 : Vec d) 1, f ω x

/-- The stationary mean in Appendix A. -/
@[expose] noncomputable def stationaryMean (μ : Measure Ω) (f : Ω → Vec d → E) : E :=
  ∫ ω, unitCellIntegral f ω ∂μ

theorem unitCellIntegral_stronglyMeasurable {f : Ω → Vec d → E}
    (hf : StronglyMeasurable (Function.uncurry f)) :
    StronglyMeasurable (unitCellIntegral f) :=
  hf.integral_prod_right'

theorem unitCellIntegral_integrable {μ : Measure Ω} {f : Ω → Vec d → E}
    (hf : Integrable (Function.uncurry f) (μ.prod (volume.restrict (openCube (0 : Vec d) 1)))) :
    Integrable (unitCellIntegral f) μ :=
  hf.integral_prod_left

omit [MeasurableSpace Ω] in
theorem IsLatticeStationary.unitCellIntegral_translate [CompleteSpace E]
    {τ : (Fin d → ℤ) → Ω → Ω} {f : Ω → Vec d → E}
    (h : IsLatticeStationary τ f) (z : Fin d → ℤ) (ω : Ω) :
    (∫ x in translateSet (latticeCast z) (openCube 0 1), f ω x) =
      unitCellIntegral f (τ z ω) := by
  rw [← setIntegral_comp_addRight_translateSet]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => h ω x z)

theorem IsLatticeStationary.identDistrib_translatedCellIntegral
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω}
    {τ : (Fin d → ℤ) → Ω → Ω} {f : Ω → Vec d → E}
    (h : IsLatticeStationary τ f) (hf : StronglyMeasurable (Function.uncurry f))
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ) (z : Fin d → ℤ) :
    IdentDistrib (fun ω => ∫ x in translateSet (latticeCast z) (openCube 0 1), f ω x)
      (unitCellIntegral f) μ μ := by
  have heq : (fun ω => ∫ x in translateSet (latticeCast z) (openCube 0 1), f ω x) =
      unitCellIntegral f ∘ τ z := funext (h.unitCellIntegral_translate z)
  rw [heq]
  have hm := (unitCellIntegral_stronglyMeasurable hf).measurable
  exact ⟨(hm.comp (hτ z).measurable).aemeasurable, hm.aemeasurable,
    by rw [← Measure.map_map hm (hτ z).measurable, (hτ z).map_eq]⟩

end SpontaneousStochasticity.Ergodic
