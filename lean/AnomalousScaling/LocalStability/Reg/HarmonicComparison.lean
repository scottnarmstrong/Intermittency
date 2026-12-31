module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.HarmonicReplacement
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Arithmetic
public import Algsuperdiff.StochasticProcess.Common.Regularity.UnitCubeDirichletPoincare
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderEnergy

/-!
# Harmonic comparison for interior regularity

Freezing the skew part leaves the equation invariant. Normalizing the remaining scalar
part puts the equation on a ball in the form of ABK's scalar-source energy comparison.
-/

public section

namespace AnomalousScaling.LocalStability.Reg

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open DivergenceFormProcess.Form
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem normalizedFrozen_scalarEquation {W : Set (Vec d)} {a : CoeffField d}
    {s : ℝ} {z : Vec d} (hk : symmPart (a z) = s • (1 : Mat d))
    {u : H1Function W} {f : Vec d → ℝ} (hu : IsScalarForcedWeakSolution a W f u) :
    IsMatrixDivFormWeakSolutionZerothOrderOn (normalizedFrozenCoeff s a z) W u
      (fun x ↦ s⁻¹ * f x) 0 := by
  have heq := (isScalarForcedWeakSolution_sub_skew_const
    (sub_scalar_one_isSkew_of_symmPart_eq hk)).2 hu
  intro v
  have hflux : (fun x ↦ vecDot (matVecMul (normalizedFrozenCoeff s a z x) (u.grad x))
      (v.toH1Function.grad x)) = fun x ↦
        s⁻¹ * vecDot (matVecMul (a x - (a z - s • (1 : Mat d))) (u.grad x))
          (v.toH1Function.grad x) := by
    funext x
    change vecDot (((s⁻¹ : ℝ) • (a x - (a z - s • (1 : Mat d)))).mulVec _) _ = _
    rw [Matrix.smul_mulVec]
    exact vecDot_smul_left _ _ _
  rw [hflux, integral_const_mul, heq.2 v]
  simp [vecDot, mul_assoc, integral_const_mul]

/-- On a small-contrast ball, the gradient error of harmonic replacement is bounded by the
coefficient contrast times the gradient energy and the radius times the scalar source. The
contrast is measured after subtracting the skew part at the centre and dividing by the scalar
symmetric part there. -/
theorem exists_harmonicComparison_frozen [NeZero d] (z : Vec d) {r : ℝ} (hr : 0 < r)
    {a : CoeffField d} {u : H1Function (euclideanBall z r)} {f : Vec d → ℝ} {s δ : ℝ}
    (hs : 0 < s) (hk : symmPart (a z) = s • (1 : Mat d))
    (ha : ContinuousOn a (euclideanBall z r))
    (hδ : 0 ≤ δ) (hsmall : δ ≤ smallContrastThreshold d (1 / 2))
    (hcontrast : CoefficientIdentityDistanceLE (euclideanBall z r)
      (normalizedFrozenCoeff s a z) δ)
    (hu : IsScalarForcedWeakSolution a (euclideanBall z r) f u)
    (hf : MemScalarLInfOn (euclideanBall z r) f) :
    ∃ h : H1Function (euclideanBall z r), IsUnitWeaklyHarmonicOn (euclideanBall z r) h ∧
      vectorNormalizedL2On (euclideanBall z r) (fun x ↦ h.grad x - u.grad x) ≤
        2 * δ * vectorNormalizedL2On (euclideanBall z r) u.grad +
          4 * unitCubeDirichletPoincareExplicit d * (d : ℝ) * r *
            (s⁻¹ * scalarLInfSizeOn (euclideanBall z r) f) := by
  let W := euclideanBall z r
  let b := normalizedFrozenCoeff s a z
  have hbc : ContinuousOn b W :=
    continuousOn_normalizedFrozenCoeff (ha.sub continuousOn_const) z
  have hb : AEMeasurable b (volume.restrict W) := by
    refine aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ ?_
    exact ((continuous_apply_apply i j).comp_continuousOn hbc).aemeasurable
      (isOpen_euclideanBall z r).measurableSet
  let b' := hb.mk b
  have hb' : Measurable b' := hb.measurable_mk
  have hsmall' : CoefficientIdentityDistanceLE W b' δ := by
    filter_upwards [hcontrast, hb.ae_eq_mk] with x hx hxe
    change b x = b' x at hxe
    rwa [← hxe]
  have hu' : IsMatrixDivFormWeakSolutionZerothOrderOn b' W u (fun x ↦ s⁻¹ * f x) 0 := by
    intro v
    refine (integral_congr_ae ?_).trans (normalizedFrozen_scalarEquation hk hu v)
    filter_upwards [hb.ae_eq_mk] with x hx
    change b x = b' x at hx
    rw [← hx]
  obtain ⟨h, ρ, hh, _, hgrad, henergy⟩ :=
    exists_unitHarmonicReplacement_euclideanBall z hr u
  have hnorm : vectorNormalizedL2On W h.grad ≤ vectorNormalizedL2On W u.grad := by
    unfold vectorNormalizedL2On normalizedL2On volumeAverage
    apply Real.sqrt_le_sqrt
    simp only [euclideanNorm_sq]
    exact mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hg : MemLp (fun x ↦ s⁻¹ * f x) 2 (volume.restrict W) := hu.1.const_smul s⁻¹
  have hW : 0 < (volume W).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm (Homogenization.Book.Ch01.volume_euclideanBall_toReal_ne_zero z hr))
  have hforcing : normalizedL2On W (fun x ↦ s⁻¹ * f x) ≤ s⁻¹ * scalarLInfSizeOn W f := by
    rw [normalizedL2On_const_mul, abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact mul_le_mul_of_nonneg_left (normalizedL2On_le_scalarLInfSizeOn Set.Subset.rfl hW hf)
      (inv_nonneg.mpr hs.le)
  have hbound := harmonicComparison_normalizedEnergy_zerothOrder z hr hb' hsmall'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hδ hsmall hu' hg (MemLp.zero) hh hgrad
  have hdiff : (fun x ↦ h.grad x - u.grad x) = ρ.toH1Function.grad := by
    funext x
    rw [hgrad, add_sub_cancel_left]
  refine ⟨h, hh, ?_⟩
  rw [hdiff]
  have hz : vectorNormalizedL2On W (0 : Vec d → Vec d) = 0 := by
    simp [vectorNormalizedL2On, normalizedL2On, volumeAverage, euclideanNorm, vecNormSq, vecDot]
  rw [hz, mul_zero, add_zero] at hbound
  exact hbound.trans (add_le_add (mul_le_mul_of_nonneg_left hnorm (by positivity))
    (mul_le_mul_of_nonneg_left hforcing (by
      have := unitCubeDirichletPoincareExplicit_nonneg d
      positivity)))

end

end AnomalousScaling.LocalStability.Reg
