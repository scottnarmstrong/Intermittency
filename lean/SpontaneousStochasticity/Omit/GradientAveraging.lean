module

public import SpontaneousStochasticity.Omit.BoxAverage
public import SpontaneousStochasticity.Omit.MovingAverageH1
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Dirmean.LocalPairing

/-! # The moving gradient on the full expansion window -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

/-- The box average on the stationary carrier equals integration against
normalized volume on the centered window. -/
theorem omission_box_average_integral_ae {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (n : ℤ) (F : ShellGradientL2 P) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    let η := normalizedVolumeMeasureOn Q
    (omissionBoxAverage hP n F : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      fun ω => ∫ y, shellRealization F ω y ∂η := by
  intro Q η
  let : IsProbabilityMeasure η := isProbabilityMeasure_normalizedVolumeMeasureOn
    (by rw [Classical.volume_openCube_side _ (by positivity)]; exact ENNReal.ofReal_pos.mpr (by positivity))
    (by rw [Classical.volume_openCube_side _ (by positivity)]; exact ENNReal.ofReal_ne_top)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr (by
    change volume (openCube (0 : Vec d) ((3 : ℝ) ^ n)) ≠ ⊤
    rw [Classical.volume_openCube_side _ (by positivity)]
    exact ENNReal.ofReal_ne_top)
  filter_upwards [omissionBoxAverage_toVec_ae hP n F,
    ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable F).measurable (Lp.memLp F) (volume.restrict Q),
    ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable F).measurable (Lp.memLp F) η]
    with ω hω hvol hη
  let T := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  apply (HilbertVec.continuousLinearEquivVec d).injective
  change (omissionBoxAverage hP n F ω).toVec = T (∫ y, shellRealization F ω y ∂η)
  rw [hω, ← T.integral_comp_comm (hη.integrable one_le_two)]
  exact (integral_normalizedVolumeMeasureOn_eq_volumeAverageVec (T.integrable_comp (hvol.integrable one_le_two))).symm

/-- The box average of a stationary realization commutes with the spatial
shift on a common almost-sure set of sample and spatial coordinates. -/
theorem ae_omission_moving_gradient {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (n : ℤ) (F : ShellGradientL2 P) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    let η := normalizedVolumeMeasureOn Q
    ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume,
      shellRealization (omissionBoxAverage hP n F) ω x =
        ∫ y, shellRealization F ω (x + y) ∂η := by
  intro Q η
  have he := omission_box_average_integral_ae hP n F
  refine (ae_ae_shellRealization_congr hP he).mono fun ω hω => hω.mono fun x hx => hx.trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change F (ShellField.translateSequence y (ShellField.translateSequence x ω)) =
    F (ShellField.translateSequence (x + y) ω)
  apply congrArg (⇑F)
  funext k
  apply ShellField.ext
  intro t
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc, add_comm x y]

/-- Every translate of the smaller averaging window centered in the
expansion cube lies in its threefold enlargement. -/
theorem omission_moving_windows_inside {d : ℕ} (a b : ℤ) (h : a ≤ b) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ a)
    let W := openCube (0 : Vec d) ((3 : ℝ) ^ b)
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ (b + 1))
    ∀ᵐ y ∂normalizedVolumeMeasureOn Q, translateSet y W ⊆ U := by
  intro Q W U
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hη : ∀ᵐ y ∂normalizedVolumeMeasureOn Q, y ∈ Q := by
    unfold normalizedVolumeMeasureOn
    exact (ae_restrict_mem hQ).filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [hη] with y hy x hx
  have hx' := mem_translateSet_iff_sub_mem.mp hx
  have hscale : (3 : ℝ) ^ a ≤ (3 : ℝ) ^ b := zpow_le_zpow_right₀ (by norm_num) h
  have hnext : (3 : ℝ) ^ (b + 1) = (3 : ℝ) ^ b * 3 := by
    rw [zpow_add₀ (by norm_num), zpow_one]
  intro i hi
  have hyi := hy i hi
  have hxi := hx' i hi
  change 0 - (3 : ℝ) ^ a / 2 < y i ∧ y i < 0 + (3 : ℝ) ^ a / 2 at hyi
  change 0 - (3 : ℝ) ^ b / 2 < x i - y i ∧ x i - y i < 0 + (3 : ℝ) ^ b / 2 at hxi
  change 0 - (3 : ℝ) ^ (b + 1) / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ (b + 1) / 2
  rw [hnext]
  have hpos : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
  exact ⟨by linarith only [hyi.1, hxi.1, hscale, hpos],
    by linarith only [hyi.2, hxi.2, hscale, hpos]⟩

end SpontaneousStochasticity.Omit
