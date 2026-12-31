module

public import SpontaneousStochasticity.Interfaces.Energygood
public import Algsuperdiff.Section3.Provider.BadEvents.IncrementGaugeTwoIndex
import Algsuperdiff.Frozen.Section24.LambdaSensitivityUnconditional
import Algsuperdiff.Section24.Sensitivity.Provider.Multiscale.UnitCubeTransfer
import SpontaneousStochasticity.Cellprob.UnitPullback

/-! # Lower ellipticity under the omitted-shell perturbation -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section3.Provider.BadEvents
open Algsuperdiff.Section24.Sensitivity.Provider.Multiscale

private theorem dilated_origin_coeff_agrees {d : ℕ} (a : TriadicCoeffFamily d) (k : ℤ)
    {A : CoeffField d}
    (hA : (a.coeffOn (originCube d k)).toCoeffField
      =ᵐ[volumeMeasureOn (openCubeSet (originCube d k))] A) :
    ((a.dilate (-k)).coeffOn (originCube d 0)).toCoeffField
      =ᵐ[volumeMeasureOn (openCubeSet (originCube d 0))] (fun x => A ((3 : ℝ) ^ k • x)) := by
  let Q := originCube d k
  have h := (TriadicCoeffFamily.isDilation_dilate (-k) a Q).coeff_ae_eq.trans
    (eventuallyEq_comp_undilate_of_ae_eq (-k) hA)
  rw [Cellprob.cellprob_dilate_originCube_to_unit] at h
  simpa only [undilateVec, triadicDilationFactor, zpow_neg, inv_inv] using h

private theorem block_unitLambda_eq {d : ℕ} (a : TriadicCoeffFamily d) (k : ℤ) (s : ℝ) :
    unitCubeLambda s (.finite 2) ((a.dilate (-k)).coeffOn (originCube d 0)) =
      lambdaSq (originCube d k) s (.finite 2) a := by
  rw [unitCubeLambda_characterization _ _ _ (a.dilate (-k)) (CoeffOn.AEEq.refl _)]
  have he := lambdaSq_dilate (TriadicCoeffFamily.isDilation_dilate (-k) a)
    (originCube d k) s (.finite 2)
  rwa [Cellprob.cellprob_dilate_originCube_to_unit] at he

/-- The lower-ellipticity sensitivity estimate at the two indices in
sections/06-rate.tex:144, in the coordinates of the physical cube. -/
theorem exists_block_lambda_transfer {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ) (a b : TriadicCoeffFamily d)
      (A : CoeffField d) (f : ShellField d),
      let Q := originCube d k
      (a.coeffOn Q).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet Q)] A →
      (b.coeffOn Q).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet Q)] (fun x => A x + f x) →
      (lambdaSq Q (1 / 4) (.finite 2) b)⁻¹ ≤
        6 * (1 + C * (cubeUnitCube Q f).gradientW1Infinity *
          (lambdaSq Q (1 / 32) (.finite 2) a)⁻¹) ^ (8 / 15 : ℝ) *
          (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := lambda_sensitivity_unconditional hd
  refine ⟨C, hC, ?_⟩
  intro k a b A f Q ha hb
  let a₁ := (a.dilate (-k)).coeffOn (originCube d 0)
  let b₁ := (b.dilate (-k)).coeffOn (originCube d 0)
  let B := cubeUnitCube Q f
  let b' := perturbCoeffOn (cubeDomain (originCube d 0)) a₁ B.toLInfSkewMatrixFieldOn 1
  have hab : CoeffOn.AEEq b₁ b' := by
    filter_upwards [dilated_origin_coeff_agrees a k ha, dilated_origin_coeff_agrees b k hb] with x hx hy
    rw [perturbCoeffOn_toCoeffField, one_smul, show a₁.toCoeffField x = _ from hx,
      show b₁.toCoeffField x = _ from hy]
    change _ = _ + (cubeUnitCube Q f).toLInfSkewMatrixFieldOn.1.1 x
    rw [cubeUnitCube_value]
    have hz : cubeBasePoint Q = 0 := by
      change cubeBasePoint (originCube d k) = 0
      funext i
      simp [cubeBasePoint, originCube]
    simp only [hz, add_zero]
    rfl
  have hbunit : unitCubeLambda (1 / 4) (.finite 2) b' = lambdaSq Q (1 / 4) (.finite 2) b := by
    rw [unitCubeLambda_characterization _ _ _ (b.dilate (-k)) hab]
    exact (unitCubeLambda_characterization _ _ _ (b.dilate (-k)) (CoeffOn.AEEq.refl b₁)).symm.trans
      (block_unitLambda_eq b k (1 / 4))
  have h := hbound a₁ B (1 / 32) (1 / 4) (.finite 2)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num [MultiscaleExponent.IsAdmissible])
  change (unitCubeLambda (1 / 4) (.finite 2) b')⁻¹ ≤ _ at h
  rw [hbunit, show unitCubeLambda (1 / 32) (.finite 2) a₁ = _ from block_unitLambda_eq a k (1 / 32),
    show unitCubeLambda (1 / 4) (.finite 2) a₁ = _ from block_unitLambda_eq a k (1 / 4),
    show 2 * (1 / 4 : ℝ) / (1 - 2 * (1 / 32 : ℝ)) = 8 / 15 by norm_num] at h
  exact h

end SpontaneousStochasticity.Energygood
