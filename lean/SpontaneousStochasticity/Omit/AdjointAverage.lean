module

public import SpontaneousStochasticity.Omit.BoxAverage
public import SpontaneousStochasticity.Omit.Reflection
import SpontaneousStochasticity.Shell.Actions

/-! # The two signed box-average gradients -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Diffstat Blocks
open scoped ENNReal

/-- Box averaging commutes almost surely with simultaneous shell reflection.
The statement allows this reflection to be identified by the weak equation
of each coefficient field. -/
theorem omission_reflect_box_average_ae {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (n : ℤ) (F H : ShellGradientL2 P)
    (hH : (H : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] F ∘ ShellField.negateSequence) :
    (omissionBoxAverage hP n H : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      omissionBoxAverage hP n F ∘ ShellField.negateSequence := by
  let T := ShellField.negateSequence (d := d)
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  have ht := (Shell.measurePreserving_negate hP).quasiMeasurePreserving
  have he := ht.ae_eq_comp (omissionBoxAverage_toVec_ae hP n F)
  have hraw := ae_ae_shellRealization_congr hP hH
  filter_upwards [omissionBoxAverage_toVec_ae hP n H, he, hraw] with ω h₁ h₂ h₃
  apply (HilbertVec.continuousLinearEquivVec d).injective
  change (omissionBoxAverage hP n H ω).toVec = (omissionBoxAverage hP n F (T ω)).toVec
  rw [h₁]
  change (omissionBoxAverage hP n F (T ω)).toVec =
    volumeAverageVec Q (fun x => (shellRealization F (T ω) x).toVec) at h₂
  rw [h₂]
  have h₄ : (fun x => (shellRealization H ω x).toVec) =ᵐ[volume.restrict Q]
      fun x => (shellRealization F (T ω) x).toVec := by
    refine (h₃.filter_mono (ae_mono Measure.restrict_le_self)).mono fun x hx => ?_
    have he := congrArg HilbertVec.toVec hx
    dsimp only [shellRealization, Function.comp_apply] at he ⊢
    rw [Shell.translate_negate]
    exact he
  ext i
  change (volume Q).toReal⁻¹ * (∫ x in Q, (shellRealization H ω x).toVec i) =
    (volume Q).toReal⁻¹ * (∫ x in Q, (shellRealization F (T ω) x).toVec i)
  exact congrArg (fun y : ℝ => (volume Q).toReal⁻¹ * y)
    (integral_congr_ae (h₄.fun_comp fun v => v i))

/-- The base cutoff moving-box error has identical annealed moments for the
forward and adjoint gradients on the same law. -/
theorem omission_base_box_adjoint_moment {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (m n : ℤ) (ν : {v : ℝ // 0 < v}) (e : Vec d) (p : ℝ≥0∞) :
    let hκ := retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    eLpNorm (⇑(omissionBoxAverage hP n H)) p P.toMeasure =
      eLpNorm (⇑(omissionBoxAverage hP n F)) p P.toMeasure := by
  intro hκ F H
  have hneg := omission_adjoint_by_reflection hP hκ
    (fun ω => omission_retained_negation m ∅ ∅ ω 0) ν e
  rw [eLpNorm_congr_ae (omission_reflect_box_average_ae hP n F H hneg)]
  exact eLpNorm_comp_measurePreserving (Lp.stronglyMeasurable _).aestronglyMeasurable
    (Shell.measurePreserving_negate hP)

end SpontaneousStochasticity.Omit
