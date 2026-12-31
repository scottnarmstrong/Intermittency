module

public import SpontaneousStochasticity.Riesz.BoxFrequency
public import SpontaneousStochasticity.Classical.CubeGeometry
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The anisotropic spatial boxes and their Fourier weights -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Homogenization
open scoped ENNReal FourierTransform RealInnerProductSpace

variable {d : ℕ}

private noncomputable def axisProjection (n : (EuclideanSpace ℝ (Fin d))) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) :=
  (innerSL ℝ n).smulRight n

private theorem axisProjection_apply (n x : (EuclideanSpace ℝ (Fin d))) :
    axisProjection n x = ⟪x, n⟫ • n := by
  simp only [axisProjection, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_comm n x]

private theorem axisProjection_idem {n : (EuclideanSpace ℝ (Fin d))} (hn : ‖n‖ = 1) (x : (EuclideanSpace ℝ (Fin d))) :
    axisProjection n (axisProjection n x) = axisProjection n x := by
  simp only [axisProjection_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one]

private noncomputable def axisStretch (a b : ℝ) (n : (EuclideanSpace ℝ (Fin d))) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)) :=
  a • axisProjection n + b • (ContinuousLinearMap.id ℝ ((EuclideanSpace ℝ (Fin d))) - axisProjection n)

private theorem axisStretch_apply (a b : ℝ) (n x : (EuclideanSpace ℝ (Fin d))) :
    axisStretch a b n x = a • axisProjection n x + b • (x - axisProjection n x) :=
  rfl

private theorem axisStretch_comp {n : (EuclideanSpace ℝ (Fin d))} (hn : ‖n‖ = 1) (a b c e : ℝ) (x : (EuclideanSpace ℝ (Fin d))) :
    axisStretch a b n (axisStretch c e n x) = axisStretch (a * c) (b * e) n x := by
  simp only [axisStretch_apply, map_add, map_sub, map_smul, axisProjection_idem hn, sub_self,
    smul_zero, add_zero, add_sub_cancel_left, smul_smul, mul_comm c a, mul_comm e b]

private theorem axisStretch_one (n x : (EuclideanSpace ℝ (Fin d))) : axisStretch 1 1 n x = x := by
  rw [axisStretch_apply, one_smul, one_smul, add_sub_cancel]

/-- The box length grows like R along the unit vector n and like R²
in its orthogonal complement. -/
noncomputable def anisotropicBoxStretch (R : ℝ) (hR : R ≠ 0) (n : (EuclideanSpace ℝ (Fin d))) (hn : ‖n‖ = 1) :
    (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (EuclideanSpace ℝ (Fin d)) :=
  (LinearEquiv.ofLinearMap (axisStretch R (R ^ 2) n).toLinearMap
    (axisStretch R⁻¹ (R ^ 2)⁻¹ n).toLinearMap
    (by
      apply LinearMap.ext
      intro x
      change axisStretch R (R ^ 2) n (axisStretch R⁻¹ (R ^ 2)⁻¹ n x) = x
      rw [axisStretch_comp hn, mul_inv_cancel₀ hR, mul_inv_cancel₀ (pow_ne_zero _ hR),
        axisStretch_one])
    (by
      apply LinearMap.ext
      intro x
      change axisStretch R⁻¹ (R ^ 2)⁻¹ n (axisStretch R (R ^ 2) n x) = x
      rw [axisStretch_comp hn, inv_mul_cancel₀ hR, inv_mul_cancel₀ (pow_ne_zero _ hR),
        axisStretch_one])).toContinuousLinearEquiv

theorem anisotropicBoxStretch_symm_apply (R : ℝ) (hR : R ≠ 0) (n : (EuclideanSpace ℝ (Fin d))) (hn : ‖n‖ = 1)
    (w : (EuclideanSpace ℝ (Fin d))) : (anisotropicBoxStretch R hR n hn).symm w = anisotropicBoxFrequency R n w := by
  change axisStretch R⁻¹ (R ^ 2)⁻¹ n w = _
  rw [axisStretch_apply, axisProjection_apply, anisotropicBoxFrequency]

private theorem inner_anisotropicBoxStretch (R : ℝ) (hR : R ≠ 0) (n : (EuclideanSpace ℝ (Fin d))) (hn : ‖n‖ = 1)
    (x w : (EuclideanSpace ℝ (Fin d))) : ⟪anisotropicBoxStretch R hR n hn x, w⟫ =
      ⟪x, anisotropicBoxStretch R hR n hn w⟫ := by
  change ⟪axisStretch R (R ^ 2) n x, w⟫ = ⟪x, axisStretch R (R ^ 2) n w⟫
  simp only [axisStretch_apply, axisProjection_apply, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm n w]
  ring

/-- The unit triadic cube in Euclidean coordinates. -/
def rieszUnitCube (d : ℕ) : Set ((EuclideanSpace ℝ (Fin d))) :=
  WithLp.ofLp ⁻¹' openCube (0 : Vec d) 1

private theorem measurableSet_unitOpenCube (d : ℕ) : MeasurableSet (openCube (0 : Vec d) 1) := by
  rw [Classical.openCube_eq_supBall _ zero_lt_one]
  exact Metric.isOpen_ball.measurableSet

theorem measurableSet_rieszUnitCube (d : ℕ) : MeasurableSet (rieszUnitCube d) :=
  (PiLp.volume_preserving_ofLp (Fin d)).measurable (measurableSet_unitOpenCube d)

theorem volume_rieszUnitCube (d : ℕ) : volume (rieszUnitCube d) = 1 := by
  have hc : MeasurableSet (openCube (0 : Vec d) 1) :=
    (measurableSet_unitOpenCube d)
  rw [rieszUnitCube, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hc.nullMeasurableSet,
    Classical.volume_openCube_side _ zero_lt_one, one_pow, ENNReal.ofReal_one]

/-- The source's box A_R □₀. -/
def rieszAnisotropicBox (R : ℝ) (hR : R ≠ 0) (n : (EuclideanSpace ℝ (Fin d))) (hn : ‖n‖ = 1) : Set ((EuclideanSpace ℝ (Fin d))) :=
  (anisotropicBoxStretch R hR n hn).symm ⁻¹' rieszUnitCube d

theorem measurableSet_rieszAnisotropicBox (R : ℝ) (hR : R ≠ 0) (n : (EuclideanSpace ℝ (Fin d))) (hn : ‖n‖ = 1) :
    MeasurableSet (rieszAnisotropicBox R hR n hn) :=
  (anisotropicBoxStretch R hR n hn).symm.continuous.measurable (measurableSet_rieszUnitCube d)

private theorem volume_rieszAnisotropicBox_det (R : ℝ) (hR : R ≠ 0)
    (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) :
    volume (rieszAnisotropicBox R hR n hn) =
      ENNReal.ofReal |(LinearMap.det (anisotropicBoxStretch R hR n hn).symm.toLinearEquiv.toLinearMap)⁻¹| := by
  let A := (anisotropicBoxStretch R hR n hn).symm
  have hd : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) hd
  change Measure.map A volume = _ at hm
  change volume (A ⁻¹' rieszUnitCube d) = _
  rw [← Measure.map_apply A.continuous.measurable (measurableSet_rieszUnitCube d), hm,
    Measure.smul_apply, volume_rieszUnitCube, smul_eq_mul, mul_one]

private theorem map_volume_anisotropicBoxStretch_symm (R : ℝ) (hR : R ≠ 0)
    (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) :
    Measure.map (anisotropicBoxStretch R hR n hn).symm volume =
      volume (rieszAnisotropicBox R hR n hn) • volume := by
  rw [volume_rieszAnisotropicBox_det]
  exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (anisotropicBoxStretch R hR n hn).symm.toLinearEquiv.isUnit_det'.ne_zero

theorem volume_rieszAnisotropicBox_pos (R : ℝ) (hR : R ≠ 0)
    (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) :
    0 < volume (rieszAnisotropicBox R hR n hn) := by
  rw [volume_rieszAnisotropicBox_det]
  exact ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero
    (anisotropicBoxStretch R hR n hn).symm.toLinearEquiv.isUnit_det'.ne_zero))

theorem volume_rieszAnisotropicBox_ne_top (R : ℝ) (hR : R ≠ 0)
    (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) :
    volume (rieszAnisotropicBox R hR n hn) ≠ ∞ := by
  rw [volume_rieszAnisotropicBox_det]
  exact ENNReal.ofReal_ne_top

/-- Change variables from the stretched spatial box back to its unit cube. -/
theorem integral_comp_anisotropicBoxStretch_symm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : ℝ) (hR : R ≠ 0) (n : (EuclideanSpace ℝ (Fin d))) (hn : ‖n‖ = 1) (g : (EuclideanSpace ℝ (Fin d)) → H) :
    (∫ x, g ((anisotropicBoxStretch R hR n hn).symm x)) =
      (volume (rieszAnisotropicBox R hR n hn)).toReal • ∫ x, g x := by
  let A := (anisotropicBoxStretch R hR n hn).symm
  calc
    _ = ∫ x, g x ∂Measure.map A volume := (A.toHomeomorph.measurableEmbedding.integral_map g).symm
    _ = _ := by
      rw [map_volume_anisotropicBoxStretch_symm R hR n hn, integral_smul_measure]

/-- Fourier transform of the indicator of the stretched cube. -/
theorem fourier_indicator_rieszAnisotropicBox (R : ℝ) (hR : R ≠ 0) (n : (EuclideanSpace ℝ (Fin d))) (hn : ‖n‖ = 1)
    (w : (EuclideanSpace ℝ (Fin d))) :
    𝓕 ((rieszAnisotropicBox R hR n hn).indicator (fun _ => (1 : ℂ))) w =
      (volume (rieszAnisotropicBox R hR n hn)).toReal •
        𝓕 ((rieszUnitCube d).indicator (fun _ => (1 : ℂ))) (anisotropicBoxStretch R hR n hn w) := by
  let A := anisotropicBoxStretch R hR n hn
  rw [Real.fourier_eq, Real.fourier_eq,
    ← integral_comp_anisotropicBoxStretch_symm R hR n hn]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have h : ⟪A.symm x, A w⟫ = ⟪x, w⟫ := by
    rw [← inner_anisotropicBoxStretch R hR n hn]
    exact congrArg (fun z : (EuclideanSpace ℝ (Fin d)) => ⟪z, w⟫) (A.apply_symm_apply x)
  change _ = Real.fourierChar (-⟪A.symm x, A w⟫) •
    (rieszUnitCube d).indicator (fun _ => (1 : ℂ)) (A.symm x)
  rw [h]
  rfl

end SpontaneousStochasticity.Riesz
