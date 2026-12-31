module

public import AnomalousScaling.Prelim.Compare.FaceGeometry
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Common.SubGaussian.Basic
import AnomalousScaling.TwoLevel.B12.LocalizedPairing
import QuenchedIntermittency.Separation.Direction.Expect
import QuenchedIntermittency.Ext.UpdB.OrderResponse.SquareAverage

/-! # The spatial energy of a shell

The pointwise shell estimate and Jensen's inequality give a uniform bound
for its spatially normalized (L^2) norm. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency

/-- The spatially normalized shell energy has the same sub-Gaussian scale as a
point evaluation. A translation of the evaluation has no effect on the bound. -/
theorem qordShellEnergy {d : ℕ} (M : ABKModel d) (k : ℤ) (x : Vec d) {U : Set (Vec d)}
    (hU : MeasurableSet U) (hb : Bornology.IsBounded U) (hvol : volume U ≠ 0) :
    let Y := fun ω : ℤ → ShellField d ↦ normalizedL2On U (fun z ↦ matrixOperatorNorm (ω k (z + x)))
    Measurable Y ∧ psi2Norm Y M.P.toMeasure ≤ ENNReal.ofReal (2 * (3 : ℝ) ^ (M.gamma * k)) := by
  intro Y
  let ν := normalizedVolumeMeasureOn U
  have hfin : volume U ≠ ⊤ := hb.measure_lt_top.ne
  let _ : IsProbabilityMeasure ν := ⟨by
    simp only [ν, normalizedVolumeMeasureOn_def, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.inv_mul_cancel hvol hfin]⟩
  let F (p : (ℤ → ShellField d) × Vec d) := matrixOperatorNorm (p.1 k (p.2 + x))
  have hF : Measurable F := by
    apply ShellField.continuous_matrixOperatorNorm.measurable.comp
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    let g (ω : ℤ → ShellField d) : ℤ → ShellField d := fun _ ↦ ω k
    have hg : Measurable g := Measurable.of_eval (fun _ ↦ measurable_pi_apply k)
    exact (Separation.qidir_measurable_shell_uncurry hg i j).comp
      ((measurable_snd.add_const x).prodMk measurable_fst)
  have he : Y = fun ω ↦ Real.sqrt (∫ z, F (ω, z) ^ 2 ∂ν) := by
    funext ω
    change normalizedL2On U (fun z ↦ F (ω, z)) = _
    dsimp only [ν]
    rw [normalizedL2On, volumeAverage, normalizedVolumeMeasureOn_def,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rw [he]
  refine ⟨Real.continuous_sqrt.measurable.comp ((hF.pow_const 2).stronglyMeasurable.integral_prod_right').measurable, ?_⟩
  refine qordPsi2Norm_squareAverage hF ?_ (by positivity) ?_
  · intro ω
    have hc : Continuous fun z ↦ F (ω, z) ^ 2 :=
      (ShellField.continuous_matrixOperatorNorm.comp ((ω k).1.1.continuous.comp
        (continuous_id.add continuous_const))).pow 2
    obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    apply Integrable.of_bound hc.aestronglyMeasurable B
    have hae : ∀ᵐ z ∂ν, z ∈ U := by
      change ∀ᵐ z ∂((volume U)⁻¹ • volume.restrict U), z ∈ U
      rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hfin)]
      exact ae_restrict_mem hU
    exact hae.mono fun z hz ↦ hB z (subset_closure hz)
  · exact .of_forall fun z ↦ TwoLevel.psi2Norm_twoLevel_shellValue_le M k (z + x)

end QuenchedIntermittency
