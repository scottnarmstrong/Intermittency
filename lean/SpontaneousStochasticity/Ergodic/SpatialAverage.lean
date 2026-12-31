module

public import SpontaneousStochasticity.Ergodic.StationaryMean
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Dynamics.Ergodic.Action.Basic
import SpontaneousStochasticity.Ergodic.Pointwise
import SpontaneousStochasticity.Ergodic.Boundary
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The spatial ergodic theorem of Appendix A -/

public section

namespace SpontaneousStochasticity.Ergodic

open Filter Homogenization MeasureTheory Set
open scoped ENNReal Pointwise Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {τ : (Fin d → ℤ) → Ω → Ω}

private theorem ae_tendsto_stationary_dilateIntegral_real
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ z, (τ z) ⁻¹' s =ᵐ[μ] s) →
      EventuallyEmptyOrUniv s (ae μ))
    {f : Ω → Vec d → ℝ} (hf : StronglyMeasurable (Function.uncurry f))
    (hs : IsLatticeStationary τ f)
    (hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (openCube (0 : Vec d) 1))))
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∀ᵐ ω ∂μ, Tendsto (fun R : ℝ => (R ^ d)⁻¹ * ∫ x in R • U, f ω x)
      atTop (𝓝 (volume.real U * stationaryMean μ f)) := by
  obtain ⟨A₀, hA₀⟩ := isBounded_iff_forall_norm_le.mp hUb
  let A := max 0 A₀
  have ha : 0 ≤ A := le_max_left _ _
  have hA : ∀ x ∈ U, ‖x‖ ≤ A := fun x hx => (hA₀ x hx).trans (le_max_right _ _)
  let s (R : ℝ) := dilateInteriorCells U A R
  let Q (R : ℝ) := ⋃ z ∈ s R, latticeCell z
  have hshape : ∀ᶠ R in (atTop : Filter ℝ),
      s R ⊆ latticeCube 0 (dilateLatticeRadius A R) ∧ 0 ≤ (R ^ d)⁻¹ ∧
        (R ^ d)⁻¹ * (latticeCube (0 : Fin d → ℤ) (dilateLatticeRadius A R)).card ≤ (2 * A + 5) ^ d := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact ⟨dilateInteriorCells_subset_cube U A R, by positivity, dilateLattice_normalized_card ha hR⟩
  have hav := ae_tendsto_lattice_sum hτ hadd herg hshape
    (tendsto_normalized_interior_card hU hUb hA)
    (tendsto_normalized_interior_boundary hU hUb hA)
    (unitCellIntegral_stronglyMeasurable hf).measurable (unitCellIntegral_integrable hi)
  have hloc := ae_integrableOn_bounded_stationary hτ hs hi
  have hB := ae_tendsto_dilateBoundaryIntegral hτ hadd hf hs hi hU hUb ha hA
  filter_upwards [hav, hloc, hB] with ω hω hlocω hBω
  have ht := hω.add hBω
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hqs : Q R ⊆ R • U := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
    exact (mem_dilateInteriorCells hR.le hA).mp hz hxz
  have hQm : MeasurableSet (Q R) :=
    Finset.measurableSet_biUnion _ fun z _ => latticeCell_measurable z
  have hint := hlocω (R • U) (hUb.smul₀ R)
  have heq : ∫ x in Q R, f ω x = ∑ z ∈ s R, unitCellIntegral f (τ z ω) := by
    rw [integral_biUnion_finset (s R) (fun z _ => latticeCell_measurable z)
      (fun _ _ _ _ h => latticeCell_pairwiseDisjoint h)]
    · simp only [latticeCell_average_translate hs]
    · exact fun z hz => hint.mono_set ((mem_dilateInteriorCells hR.le hA).mp hz)
  change (R ^ d)⁻¹ * (∑ z ∈ s R, unitCellIntegral f (τ z ω)) +
    (R ^ d)⁻¹ * (∫ x in R • U \ Q R, f ω x) = _
  rw [← heq, setIntegral_sdiff hQm hint hqs, ← mul_add, add_sub_cancel]

/-- The spatial integral of the rescaled stationary field on a fixed bounded
open set tends almost surely to its volume times the stationary mean. -/
theorem ae_tendsto_stationary_rescaledIntegral
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ z, (τ z) ⁻¹' s =ᵐ[μ] s) →
      EventuallyEmptyOrUniv s (ae μ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {f : Ω → Vec d → E} (hf : StronglyMeasurable (Function.uncurry f))
    (hs : IsLatticeStationary τ f)
    (hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (openCube (0 : Vec d) 1))))
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∀ᵐ ω ∂μ, Tendsto (fun R : ℝ => ∫ x in U, f ω (R • x))
      atTop (𝓝 (volume.real U • stationaryMean μ f)) := by
  let e := (Module.finBasis ℝ E).equivFunL
  let L (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  have hloc := ae_integrableOn_bounded_stationary hτ hs hi
  have hmean (i) : stationaryMean μ (fun ω x => L i (f ω x)) = L i (stationaryMean μ f) := by
    have hsec : ∀ᵐ ω ∂μ, unitCellIntegral (fun ω x => L i (f ω x)) ω =
        L i (unitCellIntegral f ω) := by
      filter_upwards [hi.prod_right_ae] with ω hω
      exact (L i).integral_comp_comm hω
    rw [stationaryMean, integral_congr_ae hsec, (L i).integral_comp_comm (unitCellIntegral_integrable hi)]
    rfl
  have hall (i : Fin (Module.finrank ℝ E)) :=
    ae_tendsto_stationary_dilateIntegral_real hτ hadd herg
      ((L i).continuous.comp_stronglyMeasurable hf)
      (f := fun ω x => L i (f ω x)) (fun ω x z => congrArg (L i) (hs ω x z))
      ((L i).integrable_comp hi) hU hUb
  filter_upwards [hloc, ae_all_iff.2 hall] with ω hω hlim
  have hcoord (i) : Tendsto (fun R : ℝ => L i (∫ x in U, f ω (R • x)))
      atTop (𝓝 (L i (volume.real U • stationaryMean μ f))) := by
    have ht := hlim i
    rw [hmean i] at ht
    rw [map_smul, smul_eq_mul]
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Measure.setIntegral_comp_smul_of_pos volume (f ω) U hR,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, map_smul, smul_eq_mul,
      (L i).integral_comp_comm (hω _ (hUb.smul₀ R))]
  have hh : Tendsto (fun R : ℝ => e (∫ x in U, f ω (R • x))) atTop
      (𝓝 (e (volume.real U • stationaryMean μ f))) :=
    tendsto_pi_nhds.mpr hcoord
  have ht := (e.symm.continuous.tendsto _).comp hh
  change Tendsto (fun R : ℝ => e.symm (e (∫ x in U, f ω (R • x)))) atTop
    (𝓝 (e.symm (e (volume.real U • stationaryMean μ f)))) at ht
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using ht

/-- Appendix A, (A.9), with the volume normalization on the actual real dilate. -/
theorem ae_tendsto_stationary_spatialAverage
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ z, (τ z) ⁻¹' s =ᵐ[μ] s) →
      EventuallyEmptyOrUniv s (ae μ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {f : Ω → Vec d → E} (hf : StronglyMeasurable (Function.uncurry f))
    (hs : IsLatticeStationary τ f)
    (hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (openCube (0 : Vec d) 1))))
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUn : U.Nonempty) :
    ∀ᵐ ω ∂μ, Tendsto (fun R : ℝ => (volume.real (R • U))⁻¹ • ∫ x in R • U, f ω x)
      atTop (𝓝 (stationaryMean μ f)) := by
  have hU₀ : volume.real U ≠ 0 :=
    (ENNReal.toReal_pos (hU.measure_ne_zero volume hUn) (hUb.measure_lt_top).ne).ne'
  filter_upwards [ae_tendsto_stationary_rescaledIntegral hτ hadd herg hf hs hi hU hUb]
    with ω hω
  have ht := hω.const_smul (volume.real U)⁻¹
  rw [smul_smul, inv_mul_cancel₀ hU₀, one_smul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Measure.setIntegral_comp_smul_of_pos volume _ U hR,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_smul]
  simp only [Measure.real]
  rw [Measure.addHaar_smul_of_nonneg volume hR.le, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_inv_rev]

end SpontaneousStochasticity.Ergodic
