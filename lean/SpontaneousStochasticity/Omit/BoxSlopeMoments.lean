module

public import SpontaneousStochasticity.Omit.GradientAveraging
import SpontaneousStochasticity.Omit.SlopeMoments

/-! # Moments and integral realization of the affine box slopes -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

/-- Box averaging preserves every given stationary gradient moment of
finite order at least one. -/
theorem omission_box_correction_moment {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (n : ℤ) (F : ShellGradientL2 P)
    {p : ℝ} (hp : 1 ≤ p) (hF : MemLp (F : ShellSequence d → HilbertVec d) (ENNReal.ofReal p) P.toMeasure) :
    let V : ShellSequence d → HilbertVec d := omissionBoxAverage hP n F
    MemLp V (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm V (ENNReal.ofReal p) P.toMeasure ≤ eLpNorm F (ENNReal.ofReal p) P.toMeasure := by
  intro V
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  let η := normalizedVolumeMeasureOn Q
  have hQ : volume Q = ENNReal.ofReal (((3 : ℝ) ^ n) ^ d) :=
    Classical.volume_openCube_side _ (by positivity)
  let : IsProbabilityMeasure η := isProbabilityMeasure_normalizedVolumeMeasureOn
    (by rw [hQ]; exact ENNReal.ofReal_pos.mpr (by positivity)) (hQ.trans_ne ENNReal.ofReal_ne_top)
  have he := omission_box_average_integral_ae hP n F
  obtain ⟨hm, hn⟩ := omission_shell_average_moment hP η hp hF
  exact ⟨hm.ae_eq he.symm, (eLpNorm_congr_ae he).le.trans hn⟩

/-- Add the prescribed direction to the comparison correction and
read out any coordinate of the full affine slope. -/
theorem omission_box_slope_coordinate_moment {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (n : ℤ) (e : Vec d) (F : ShellGradientL2 P) (i : Fin d) {p : ℝ}
    (hp : 1 ≤ p) (hF : MemLp (F : ShellSequence d → HilbertVec d) (ENNReal.ofReal p) P.toMeasure) :
    let V := fun ω => (HilbertVec.ofVec e + omissionBoxAverage hP n F ω).toVec i
    MemLp V (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm V (ENNReal.ofReal p) P.toMeasure ≤
        ENNReal.ofReal ‖HilbertVec.ofVec e‖ + eLpNorm F (ENNReal.ofReal p) P.toMeasure := by
  intro V
  let A := fun ω => HilbertVec.ofVec e + omissionBoxAverage hP n F ω
  obtain ⟨hm, hn⟩ := omission_box_correction_moment hP n F hp hF
  have ha : MemLp A (ENNReal.ofReal p) P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add hm
  have hv : MemLp V (ENNReal.ofReal p) P.toMeasure := ha.eval_piLp i
  have he : eLpNorm V (ENNReal.ofReal p) P.toMeasure ≤ eLpNorm A (ENNReal.ofReal p) P.toMeasure := by
    refine eLpNorm_mono_ae hv.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    exact PiLp.norm_apply_le (A ω) i
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne'
  have ha' : eLpNorm A (ENNReal.ofReal p) P.toMeasure ≤ _ :=
    eLpNorm_add_le (f := fun _ => HilbertVec.ofVec e) (g := omissionBoxAverage hP n F)
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  rw [eLpNorm_const _ hp0 (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm] at ha'
  exact ⟨hv, he.trans (ha'.trans (add_le_add le_rfl hn))⟩

end SpontaneousStochasticity.Omit
