module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Blocksetup.Gauges
import SpontaneousStochasticity.Composite.BlockGauges
import Algsuperdiff.Frozen.Section24.LambdaSensitivityUnconditional
import Algsuperdiff.Section24.Sensitivity.Provider.Multiscale.UnitCubeTransfer

/-! # Lower ellipticity in the centered block coordinates -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section24.Sensitivity.Provider.Multiscale
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Blocksetup

private theorem blocksetup_dilated_coeff {d : ℕ} (a : TriadicCoeffFamily d) (ℓ : ℤ)
    {A : CoeffField d}
    (hA : (a.coeffOn (originCube d ℓ)).toCoeffField
      =ᵐ[volumeMeasureOn (openCubeSet (originCube d ℓ))] A) :
    ((a.dilate (-ℓ)).coeffOn (originCube d 0)).toCoeffField
      =ᵐ[volumeMeasureOn (openCubeSet (originCube d 0))] (fun x => A ((3 : ℝ) ^ ℓ • x)) := by
  let Q := originCube d ℓ
  have h := (TriadicCoeffFamily.isDilation_dilate (-ℓ) a Q).coeff_ae_eq.trans
    (eventuallyEq_comp_undilate_of_ae_eq (-ℓ) hA)
  rw [dilateCube_neg_originCube ℓ] at h
  simpa only [undilateVec, triadicDilationFactor, zpow_neg, inv_inv] using h

private theorem blocksetup_unitLambda_eq {d : ℕ} (a : TriadicCoeffFamily d) (ℓ : ℤ) :
    unitCubeLambda (1 / 4) (.finite 2) ((a.dilate (-ℓ)).coeffOn (originCube d 0)) =
      lambdaSq (originCube d ℓ) (1 / 4) (.finite 2) a := by
  rw [unitCubeLambda_characterization _ _ _ (a.dilate (-ℓ)) (CoeffOn.AEEq.refl _)]
  exact lambdaSq_originCube_dilate a ℓ (1 / 4) (.finite 2)

/-- The sensitivity factor in sections/05-contraction.tex:76 on the centered
cube, in terms of the first and second scaled derivatives. -/
theorem exists_block_inverse_ellipticity_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℤ) (σ : {s : ℝ // 0 < s}) (a b : TriadicCoeffFamily d)
      (A : CoeffField d) (f : ShellField d),
      let Q := originCube d ℓ
      (a.coeffOn Q).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet Q)] A →
      (b.coeffOn Q).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet Q)]
        (fun x => A x + f x) →
      let L := blockInverseEllipticity ℓ σ a
      let H := σ.1⁻¹ * cubeOscGauge Q f
      let S := Blocks.blockDerivativeSize ℓ 0 (ShellField.scale σ.1⁻¹ f)
      blockInverseEllipticity ℓ σ b ≤ 6 * (1 + C * H * L) * L ∧
        6 * (1 + C * H * L) * L ≤ 6 * (1 + C * S * L) * L := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hbound⟩ := lambda_sensitivity_unconditional hd
  refine ⟨C, hC, ?_⟩
  intro ℓ σ a b A f Q ha hb L H S
  let a₁ := (a.dilate (-ℓ)).coeffOn (originCube d 0)
  let b₁ := (b.dilate (-ℓ)).coeffOn (originCube d 0)
  let B := cubeUnitCube Q f
  let b' := perturbCoeffOn (cubeDomain (originCube d 0)) a₁ B.toLInfSkewMatrixFieldOn 1
  have hz : cubeBasePoint Q = 0 := by
    funext i
    simp [Q, cubeBasePoint, originCube]
  have hab : CoeffOn.AEEq b₁ b' := by
    filter_upwards [blocksetup_dilated_coeff a ℓ ha, blocksetup_dilated_coeff b ℓ hb] with x hx hy
    rw [perturbCoeffOn_toCoeffField, one_smul, show a₁.toCoeffField x = _ from hx,
      show b₁.toCoeffField x = _ from hy]
    change _ = _ + (cubeUnitCube Q f).toLInfSkewMatrixFieldOn.1.1 x
    rw [cubeUnitCube_value, hz]
    simp only [add_zero]
    rfl
  have hbu : unitCubeLambda (1 / 4) (.finite 2) b' = lambdaSq Q (1 / 4) (.finite 2) b := by
    rw [unitCubeLambda_characterization _ _ _ (b.dilate (-ℓ)) hab]
    exact lambdaSq_originCube_dilate b ℓ (1 / 4) (.finite 2)
  have h := hbound a₁ B (1 / 4) (1 / 4) (.finite 2)
    (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num [MultiscaleExponent.IsAdmissible])
  change (unitCubeLambda (1 / 4) (.finite 2) b')⁻¹ ≤ _ at h
  rw [hbu, show unitCubeLambda (1 / 4) (.finite 2) a₁ = _ from blocksetup_unitLambda_eq a ℓ,
    show (2 * (1 / 4 : ℝ) / (1 - 2 * (1 / 4))) = 1 by norm_num, Real.rpow_eq_pow, Real.rpow_one] at h
  let D := σ.1⁻¹ * B.gradientW1Infinity
  have hDH : D ≤ H :=
    mul_le_mul_of_nonneg_left (gradientW1Infinity_cubeUnitCube_le Q f)
      (inv_nonneg.mpr σ.2.le)
  have hHS : H ≤ S := by
    have h₂ := Composite.composite_block_oscGauge_le Q f σ
    rw [hz] at h₂
    exact h₂
  have hL : 0 ≤ L := mul_nonneg σ.2.le (inv_nonneg.mpr
    (lambdaSq_nonneg Q a (s := 1 / 4) (q := .finite 2) (by norm_num)
      (by norm_num [MultiscaleExponent.IsAdmissible])))
  have he : C * B.gradientW1Infinity * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ =
      C * D * L := by
    dsimp only [D, L, blockInverseEllipticity]
    change _ = C * (σ.1⁻¹ * B.gradientW1Infinity) *
      (σ.1 * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹)
    field_simp [σ.2.ne']
  rw [he] at h
  constructor
  · calc
      _ ≤ σ.1 * (6 * (1 + C * D * L) * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹) :=
        mul_le_mul_of_nonneg_left h σ.2.le
      _ = 6 * (1 + C * D * L) * L := by
        change _ = 6 * (1 + C * D * L) * (σ.1 * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹)
        ring
      _ ≤ _ := by gcongr
  · gcongr

end SpontaneousStochasticity.Blocksetup
