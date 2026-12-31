module

public import SpontaneousStochasticity.Interfaces.Energy
public import Homogenization.Sobolev.L2Ambient
import SpontaneousStochasticity.Dirmean.LpRestriction
import SpontaneousStochasticity.Dirmean.WeightedPairing

/-! # Measurability of local gradient energies and pairings -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support
open scoped InnerProductSpace

/-- Bounded weighted pairings of random L² classes are measurable, even if
the supplied spatial gradient representatives have only sectionwise meaning. -/
theorem ae_dirichlet_pairing_measurable {d : ℕ} {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {Q U : Set (Vec d)} (hUQ : U ⊆ Q) [IsFiniteMeasure (volumeMeasureOn U)]
    {X Y : S → HilbertVectorL2 Q} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {g h : S → Vec d → Vec d}
    (hg : ∀ᵐ ω ∂μ, (X ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (g ω))
    (hh : ∀ᵐ ω ∂μ, (Y ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (h ω))
    {φ : Vec d → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : 0 ≤ B) (hφB : ∀ x, ‖φ x‖ ≤ B) :
    AEMeasurable (fun ω => volumeAverage U (fun x => φ x * vecDot (g ω x) (h ω x))) μ := by
  let hmeas : volumeMeasureOn U ≤ volumeMeasureOn Q := Measure.restrict_mono hUQ le_rfl
  obtain ⟨R, hR, hRe⟩ := exists_dirichlet_Lp_restriction (E := HilbertVec d) hmeas
  obtain ⟨p, hp, hpe⟩ := exists_dirichlet_weighted_pairing U hφ hB hφB
  have hM : AEMeasurable (fun ω => (volume U).toReal⁻¹ * p (R (X ω), R (Y ω))) μ :=
    aemeasurable_const.mul (hp.measurable.comp_aemeasurable
      ((hR.measurable.comp_aemeasurable hX).prodMk (hR.measurable.comp_aemeasurable hY)))
  refine hM.congr ?_
  filter_upwards [hg, hh] with ω hgω hhω
  rw [volumeAverage, hpe _ _ _ _ ((hRe (X ω)).trans (ae_mono hmeas hgω))
    ((hRe (Y ω)).trans (ae_mono hmeas hhω))]
  simp only [hilbertifyVecField, HilbertVec.inner_def, HilbertVec.toVec_ofVec]

/-- Every restricted gradient energy is a measurable function of the
full gradient class. -/
theorem ae_dirichlet_energy_measurable {d : ℕ} {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {Q U : Set (Vec d)} (hUQ : U ⊆ Q) [IsFiniteMeasure (volumeMeasureOn U)]
    {X : S → HilbertVectorL2 Q} (hX : AEMeasurable X μ)
    {g : S → Vec d → Vec d}
    (hg : ∀ᵐ ω ∂μ, (X ω : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q] hilbertifyVecField (g ω))
    (ν s : ℝ) :
    AEMeasurable (fun ω => Interfaces.Energy.blockNormalizedEnergy ν s U (g ω)) μ := by
  have h := ae_dirichlet_pairing_measurable hUQ hX hX hg hg
    (φ := fun _ => 1) measurable_const zero_le_one (fun _ => by simp)
  simp only [one_mul] at h
  change AEMeasurable (fun ω => Real.sqrt (ν / s) * Real.sqrt
    (volumeAverage U (fun x => ‖HilbertVec.ofVec (g ω x)‖ ^ 2))) μ
  simp only [HilbertVec.norm_sq_eq_vecDot, HilbertVec.toVec_ofVec]
  exact (aemeasurable_const (b := Real.sqrt (ν / s))).mul
    (Real.continuous_sqrt.measurable.comp_aemeasurable h)

end SpontaneousStochasticity.Dirmean
