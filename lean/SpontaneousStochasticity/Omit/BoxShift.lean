module

public import SpontaneousStochasticity.Omit.CenteredResidual
import Homogenization.Geometry.Translation
import SpontaneousStochasticity.Shell.Actions

/-! # Spatial translations of the moving box gradients -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad

/-- Translating the centered window preserves its physical open side. -/
theorem omission_translate_openCube_origin {d : ℕ} (x : Vec d) (r : ℝ) :
    translateSet x (openCube (0 : Vec d) r) = openCube x r := by
  ext y
  rw [mem_translateSet_iff_sub_mem]
  constructor
  · intro h i hi
    have hh := h i hi
    change 0 - r / 2 < y i - x i ∧ y i - x i < 0 + r / 2 at hh
    change x i - r / 2 < y i ∧ y i < x i + r / 2
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  · intro h i hi
    have hh := h i hi
    change x i - r / 2 < y i ∧ y i < x i + r / 2 at hh
    change 0 - r / 2 < y i - x i ∧ y i - x i < 0 + r / 2
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

/-- The box-average gradient at an arbitrary deterministic spatial point
is the stationary realization of the centered box-average observable. -/
theorem omissionBoxFullGradient_shift_ae {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (n : ℤ) (e x : Vec d) (F : ShellGradientL2 P) :
    ∀ᵐ ω ∂P.toMeasure,
      (HilbertVec.ofVec e + shellRealization (omissionBoxAverage hP n F) ω x).toVec =
        volumeAverageVec (openCube x ((3 : ℝ) ^ n))
          (fun y => e + (shellRealization F ω y).toVec) := by
  have hT := (Shell.measurePreserving_translate hP x).quasiMeasurePreserving
  filter_upwards [hT.ae (omissionBoxFullGradient_toVec_ae hP n e F)] with ω hω
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  have he (y : Vec d) : shellRealization F (ShellField.translateSequence x ω) y =
      shellRealization F ω (y + x) := by
    apply congrArg (⇑F)
    funext k
    apply ShellField.ext
    intro t
    simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc]
  change (HilbertVec.ofVec e + omissionBoxAverage hP n F (ShellField.translateSequence x ω)).toVec = _
  rw [hω, ← omission_translate_openCube_origin x ((3 : ℝ) ^ n)]
  simp_rw [he]
  funext i
  change (volume Q).toReal⁻¹ * (∫ y in Q, (e + (shellRealization F ω (y + x)).toVec) i) =
    (volume (translateSet x Q)).toReal⁻¹ * (∫ y in translateSet x Q, (e + (shellRealization F ω y).toVec) i)
  rw [volume_translateSet_eq,
    setIntegral_comp_addRight_translateSet x Q (fun y => (e + (shellRealization F ω y).toVec) i)]

end SpontaneousStochasticity.Omit
