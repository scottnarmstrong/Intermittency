module

public import SpontaneousStochasticity.Diffstat.Gradients
public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.FieldStationary
import SpontaneousStochasticity.Compare.InterfaceSigma

/-! # Lower-shell representatives of the two cutoff basis gradients -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization MeasureTheory Blocks Grad Diffstat

/-- The full stationary cutoff gradients in either orientation admit
versions measurable for the shell σ-algebra below the cutoff. The slope
may be any deterministic vector. -/
theorem omission_cutoff_gradient_locality {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (e : Vec d) (adjoint : Bool) :
    let hk := retainedShellSum_cutoff_isStationarySkewField hP m
    let W := if adjoint then stationaryCorrection hP (stationarySkewField_neg hk) ν e
      else stationaryCorrection hP hk ν e
    ∃ f : ShellSequence d → HilbertVec d,
      @Measurable _ _ (Shell.lowerSigma m (Set.univ : Set (Vec d))) _ f ∧
        f =ᵐ[P.toMeasure] fun ω => HilbertVec.ofVec e + W ω := by
  intro hk W
  let G : {x : MeasurableSpace (ShellSequence d) // x ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel _⟩
  let κ := fun (ω : ShellSequence d) x => retainedShellSum m ∅ ∅ ω x
  have hfield : Interfaces.Fixed.isFixedCutoffField gamma m m κ G := by
    refine ⟨false, Or.inl ⟨rfl, rfl, ?_⟩⟩
    simp [κ]
  obtain ⟨F, Ft, _, _, hF, hFt, hFm, hFtm⟩ := Fixed.fixed_field_stationary_pair hP ν hfield hk e
  have hf : stationaryCorrection hP hk ν e = F := hF _ (stationaryCorrection_spec hP hk ν e)
  have heq : (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) =
      fun ω => ν.1 • (1 : Mat d) + -κ ω 0 := by
    funext ω
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hk.2.2.1]
  have hft : stationaryCorrection hP (stationarySkewField_neg hk) ν e = Ft := by
    apply hFt
    rw [heq]
    exact stationaryCorrection_spec hP (stationarySkewField_neg hk) ν e
  have hw : W ∈ lpMeas (HilbertVec d) ℝ G.1 2 P.toMeasure := by
    dsimp only [W]
    rw [hf, hft]
    cases adjoint <;> assumption
  have hW := mem_lpMeas_iff_aestronglyMeasurable.mp hw
  have hb : @AEStronglyMeasurable _ _ _ (Shell.lowerSigma m (Set.univ : Set (Vec d)))
      MeasurableSpace.pi (fun ω => HilbertVec.ofVec e + W ω) P.toMeasure := by
    rw [show Shell.lowerSigma m (Set.univ : Set (Vec d)) = G.1 from
      Compare.comparison_restrictionSigma_univ_eq_indexSigma _]
    exact aestronglyMeasurable_const.add hW
  exact ⟨hb.mk _, hb.stronglyMeasurable_mk.measurable, hb.ae_eq_mk.symm⟩

end SpontaneousStochasticity.Omit
