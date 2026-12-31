module

public import AZCondensed.Prelim.Fractional.Norms
public import Homogenization.Sobolev.Foundations.WeakHessianEuclidean
import AZCondensed.Prelim.Fractional.InterpolationUnit
import Homogenization.Sobolev.Fractional.CenteredCubeEuclideanH2
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Homogenization.Book.Ch01.Theorems.NormScaling
import Algsuperdiff.Section5.Support.Translation
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.CubeVectorH1

/-! # Fractional interpolation at a physical scale

The unit-cube interpolation bound is transferred using exact Euclidean seminorm
scaling and translation of the weak derivatives. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On normalizedVolumeMeasureOn)
open Algsuperdiff.Section5.Support
open scoped ENNReal Pointwise

namespace AZCondensed.Prelim

variable {d : ℕ}

private theorem fracSeminorm_translate (s : ℝ) (x : Vec d) (U : Set (Vec d))
    (g : Vec d → Vec d) : fracSeminorm s (translateSet x U) g =
      fracSeminorm s U (fun y ↦ g (y + x)) := by
  unfold fracSeminorm
  rw [volume_translateSet_eq]
  refine congrArg (fun I ↦ ((volume U)⁻¹ * I) ^ (1 / 2 : ℝ)) ?_
  rw [← (measurePreserving_addRight_restrict_translateSet x U).lintegral_comp_emb
    (Homeomorph.addRight x).measurableEmbedding]
  apply lintegral_congr
  intro y
  rw [← (measurePreserving_addRight_restrict_translateSet x U).lintegral_comp_emb
    (Homeomorph.addRight x).measurableEmbedding]
  simp only [euclideanDist, add_sub_add_right_eq_sub]

private theorem frac_cube_normalizedMeasure (Q : TriadicCube d) :
    normalizedVolumeMeasureOn (openCubeSet Q) = normalizedCubeMeasure Q := by
  rw [Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn_def, normalizedCubeMeasure,
    cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  congr 1
  rw [← ENNReal.ofReal_toReal (volume_openCubeSet_lt_top Q).ne, volume_openCubeSet_toReal,
    ENNReal.ofReal_inv_of_pos (cubeVolume_pos Q)]

private theorem frac_cube_l2_eq (Q : TriadicCube d) (f : Vec d → ℝ)
    (hf : MemLp f 2 (normalizedCubeMeasure Q)) :
    normalizedL2On (openCubeSet Q) f = (eLpNorm f 2 (normalizedCubeMeasure Q)).toReal := by
  have hm : MemLp f 2 (volume.restrict (openCubeSet Q)) := by
    have h := (cubeBoundedMeasurableDomain Q).memLp_normalizedVolume_iff 2 f
    rw [cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure,
      cubeBoundedMeasurableDomain_restrictedVolume_eq_restrict_openCubeSet] at h
    exact h.1 hf
  have hp : 0 < volume (openCubeSet Q) := by
    have ht : 0 < (volume (openCubeSet Q)).toReal := by rw [volume_openCubeSet_toReal]; exact cubeVolume_pos Q
    exact (ENNReal.toReal_pos_iff.mp ht).1
  rw [Algsuperdiff.Section4.Support.normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn
    hp (volume_openCubeSet_lt_top Q).ne hm,
    frac_cube_normalizedMeasure]

private theorem frac_unit_l2_eq (F : UnitCubeEuclideanL2Field d) :
    ((unitCenteredCubeDomain d).normalizedEuclideanLpENorm 2 F).toReal =
      normalizedL2On (openCubeSet (originCube d 0)) (fun y ↦ euclideanNorm (F y)) := by
  have hm : MemLp (fun y ↦ euclideanNorm (F y)) 2 (normalizedCubeMeasure (originCube d 0)) := by
    simpa only [unitCenteredCubeDomain, cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
      using F.euclideanMagnitudeMemL2
  unfold BoundedMeasurableDomain.normalizedEuclideanLpENorm BoundedMeasurableDomain.normalizedLpENorm
  rw [unitCenteredCubeDomain, cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
  exact (frac_cube_l2_eq (originCube d 0) _ hm).symm

private theorem frac_unit_gradient_eq (G : ContinuousKCompetitor d) :
    continuousKGradientNorm G = normalizedL2On (openCubeSet (originCube d 0))
      (fun y ↦ matrixFrobeniusMagnitude (G.gradient y)) := by
  have hm : MemLp (fun y ↦ matrixFrobeniusMagnitude (G.gradient y)) 2
      (normalizedCubeMeasure (originCube d 0)) := by
    simpa only [unitCenteredCubeDomain, cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
      using G.gradientFrobeniusMemL2
  unfold continuousKGradientNorm BoundedMeasurableDomain.normalizedLpNorm
    BoundedMeasurableDomain.normalizedLpFiniteENorm BoundedMeasurableDomain.normalizedLpENorm
  change (eLpNorm (fun y ↦ matrixFrobeniusMagnitude (G.gradient y)) 2 (unitCenteredCubeDomain d).normalizedVolume).toReal = _
  rw [unitCenteredCubeDomain, cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
  exact (frac_cube_l2_eq (originCube d 0) _ hm).symm

private theorem fracSeminorm_eq_centeredCube {k : ℤ} (s : FractionalOrder)
    (F : CenteredCubeEuclideanL2Field d k) :
    fracSeminorm s.1 (openCubeSet (originCube d k)) F = centeredCubeEuclideanHsESeminorm s F := by
  let Q := originCube d k
  let U := openCubeSet Q
  have hμ : centeredCubeEuclideanHsProductMeasure d k =
      ((volume U)⁻¹ • volume.restrict U).prod (volume.restrict U) := by
    rw [centeredCubeEuclideanHsProductMeasure_eq_gagliardoCubeMeasure, Gagliardo.gagliardoCubeMeasure,
      ← frac_cube_normalizedMeasure, Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn_def,
      cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hmeas := aemeasurable_centeredCubeEuclideanHsIntegrand s F
  rw [hμ] at hmeas
  rw [centeredCubeEuclideanHsESeminorm, centeredCubeEuclideanHsEnergy, hμ,
    lintegral_prod _ hmeas, lintegral_smul_measure, fracSeminorm]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, smul_eq_mul]
  congr 2
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  unfold centeredCubeEuclideanHsIntegrand
  rw [← euclideanNorm_eq_norm_ofVec, euclideanNorm_sq]
  rcases eq_or_ne x y with rfl | hxy
  · simp [vecNormSq, vecDot]
  have hp : 0 < euclideanDist x y := lt_of_le_of_ne (euclideanDist_nonneg _ _)
    (Ne.symm (fun he ↦ hxy (euclideanDist_eq_zero_iff.1 he)))
  change _ = ENNReal.ofReal (vecNormSq (F x - F y) /
    euclideanDist x y ^ ((d : ℝ) + 2 * s.1))
  rw [div_eq_mul_inv, ← Real.rpow_neg hp.le,
    ENNReal.ofReal_mul (vecNormSq_nonneg _), ENNReal.ofReal_rpow_of_pos hp]

private theorem frac_frobenius_smul (r : ℝ) (hr : 0 ≤ r) (M : Mat d) :
    matrixFrobeniusMagnitude (r • M) = r * matrixFrobeniusMagnitude M := by
  apply (sq_eq_sq₀ (matrixFrobeniusMagnitude_nonneg _)
    (mul_nonneg hr (matrixFrobeniusMagnitude_nonneg _))).1
  rw [mul_pow, sq_matrixFrobeniusMagnitude, sq_matrixFrobeniusMagnitude]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (r * M i j) ^ 2 = _
  exact mul_pow _ _ _

private theorem frac_l2_affine (x : Vec d) (k : ℤ) (f : Vec d → ℝ) :
    normalizedL2On (cube x k) f = normalizedL2On (openCubeSet (originCube d 0))
      (fun y ↦ f ((3 : ℝ) ^ k • y + x)) := by
  have hQ : cube x k = translateSet x (openCubeSet (originCube d k)) := cubeSetAt_eq_translateSet x k
  rw [hQ, openCubeSet_originCube_eq_smul_originCube_zero]
  change normalizedL2On (translateSet x ((3 : ℝ) ^ k • openCubeSet (originCube d 0))) f = _
  rw [normalizedL2On, normalizedL2On,
    Homogenization.Book.Ch01.volumeAverage_translateSet_smul_set_comp_affine_of_pos (zpow_pos three_pos k)]

private theorem frac_l2_mul (U : Set (Vec d)) (r : ℝ) (hr : 0 ≤ r) (f : Vec d → ℝ) :
    normalizedL2On U (fun y ↦ r * f y) = r * normalizedL2On U f := by
  unfold normalizedL2On
  simp_rw [mul_pow]
  change Real.sqrt (volumeAverage U (r ^ 2 • fun y ↦ f y ^ 2)) = _
  rw [volumeAverage_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]

private theorem frac_scale_arithmetic (j L k : ℤ) (hj : j ≤ L) (hL : L ≤ k) (C A B : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ENNReal.ofReal A + ENNReal.ofReal ((3 : ℝ) ^ ((L : ℝ) / 4)) *
      (ENNReal.ofReal ((3 : ℝ) ^ k)) ^ (-(1 / 4 : ℝ)) *
      ENNReal.ofReal (C * (3 : ℝ) ^ (((k - j).toNat : ℝ) / 4) *
        (A + (3 : ℝ)⁻¹ ^ (k - j).toNat * ((3 : ℝ) ^ k * B))) ≤
      ENNReal.ofReal ((1 + C) * (3 : ℝ) ^ (((L : ℝ) - j) / 4) * (A + (3 : ℝ) ^ j * B)) := by
  have hm : (((k - j).toNat : ℕ) : ℤ) = k - j := Int.toNat_of_nonneg (sub_nonneg.mpr (hj.trans hL))
  have hmR : ((k - j).toNat : ℝ) = (k : ℝ) - j := by exact_mod_cast hm
  have hr : (3 : ℝ)⁻¹ ^ (k - j).toNat * (3 : ℝ) ^ k = (3 : ℝ) ^ j := by
    rw [inv_pow, ← zpow_natCast, hm, ← zpow_neg, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hs : (3 : ℝ) ^ ((L : ℝ) / 4) * ((3 : ℝ) ^ k) ^ (-(1 / 4 : ℝ)) *
      (3 : ℝ) ^ (((k - j).toNat : ℝ) / 4) = (3 : ℝ) ^ (((L : ℝ) - j) / 4) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), hmR]
    congr 1
    ring
  have hjL : (j : ℝ) ≤ L := by exact_mod_cast hj
  have hw : 1 ≤ (3 : ℝ) ^ (((L : ℝ) - j) / 4) :=
    Real.one_le_rpow (by norm_num) (by linarith only [hjL])
  have ht : A ≤ (3 : ℝ) ^ (((L : ℝ) - j) / 4) * (A + (3 : ℝ) ^ j * B) := by
    calc
      A ≤ A + (3 : ℝ) ^ j * B := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hw
  rw [ENNReal.ofReal_rpow_of_pos (x := (3 : ℝ) ^ k) (p := -(1 / 4 : ℝ)) (zpow_pos three_pos k), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hA (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc ((3 : ℝ)⁻¹ ^ (k - j).toNat), hr]
  have he : (3 : ℝ) ^ ((L : ℝ) / 4) * ((3 : ℝ) ^ k) ^ (-(1 / 4 : ℝ)) *
      (C * (3 : ℝ) ^ (((k - j).toNat : ℝ) / 4) * (A + (3 : ℝ) ^ j * B)) =
      C * ((3 : ℝ) ^ ((L : ℝ) / 4) * ((3 : ℝ) ^ k) ^ (-(1 / 4 : ℝ)) *
        (3 : ℝ) ^ (((k - j).toNat : ℝ) / 4)) * (A + (3 : ℝ) ^ j * B) := by ring
  rw [he, hs]
  linarith only [ht]

/-- Equation (3.12). The mixed norm at scale `L` is bounded by the normalized `L²` value and
weak-gradient norm at the shorter scale `j`. The gradient magnitude is Frobenius. -/
theorem fracFullNorm_le_h1 (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (j L k : ℤ), j ≤ L → L ≤ k →
      ∀ G : Fin d → H1Function (cube x k),
        fracFullNorm L (cube x k) (fun y i ↦ G i y) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (((L : ℝ) - j) / 4) *
            (normalizedL2On (cube x k) (fun y ↦ euclideanNorm (fun i ↦ G i y)) +
              (3 : ℝ) ^ j * normalizedL2On (cube x k)
                (fun y ↦ matrixFrobeniusMagnitude (fun i ↦ (G i).grad y)))) := by
  obtain ⟨C, hC, hunit⟩ := unitCube_fractional_interpolation d
  refine ⟨1 + C, by positivity, ?_⟩
  intro x j L k hj hL G
  let Q := originCube d k
  let U := openCubeSet (originCube d 0)
  let r : ℝ := (3 : ℝ) ^ k
  have hr : 0 < r := zpow_pos three_pos k
  have hQ : cube x k = translateSet x (openCubeSet Q) := cubeSetAt_eq_translateSet x k
  have hscale : openCubeSet Q = r • U := openCubeSet_originCube_eq_smul_originCube_zero k
  let G0 : CubeVectorH1Function Q := ⟨fun i ↦ H1Function.untranslate x (castH1 hQ (G i))⟩
  let F : CenteredCubeEuclideanL2Field d k := ⟨G0.toField, by
    rw [MeasureTheory.memLp_piLp_iff]
    intro i
    simpa only [centeredCubeDomain, cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure,
      Function.comp_apply, PiLp.toLp_apply, CubeVectorH1Function.toField] using (G0.coord i).memL2_normalizedCubeMeasure⟩
  let G1 : ContinuousKCompetitor d := ⟨fun i ↦ (castH1 hscale (G0.coord i)).unscale hr⟩
  have hf (y : Vec d) : F y = (fun i ↦ G i (y + x)) := by
    funext i
    simp [F, G0, CubeVectorH1Function.toField]
  have hF1 : F.pullbackToUnit.toField = G1.toField := by
    funext y i
    change F.pullbackToUnit y i = (G1.coord i).toFun y
    rw [CenteredCubeEuclideanL2Field.pullbackToUnit_apply, hf]
    simp [G1, G0, r, centeredCubeScale]
  have hl2 : ((unitCenteredCubeDomain d).normalizedEuclideanLpENorm 2 F.pullbackToUnit).toReal =
      normalizedL2On (cube x k) (fun y ↦ euclideanNorm (fun i ↦ G i y)) := by
    rw [frac_l2_affine, frac_unit_l2_eq]
    congr 1
    funext y
    rw [CenteredCubeEuclideanL2Field.pullbackToUnit_apply, hf]
    rfl
  have hgrad : continuousKGradientNorm G1 = r * normalizedL2On (cube x k)
      (fun y ↦ matrixFrobeniusMagnitude (fun i ↦ (G i).grad y)) := by
    rw [frac_l2_affine, frac_unit_gradient_eq, ← frac_l2_mul _ _ hr.le]
    congr 1
    funext y
    have he : G1.gradient y = r • (fun i ↦ (G i).grad (r • y + x)) := by
      ext i q
      simp [G1, G0]
    rw [he]
    exact frac_frobenius_smul r hr.le (fun i ↦ (G i).grad (r • y + x))
  have hfrac : fracSeminorm (1 / 4) (cube x k) (fun y i ↦ G i y) =
      (ENNReal.ofReal r) ^ (-(1 / 4 : ℝ)) *
        euclideanHsESeminorm ⟨1 / 4, by constructor <;> norm_num⟩ F.pullbackToUnit := by
    rw [congrArg (fun V ↦ fracSeminorm (1 / 4) V (fun y i ↦ G i y)) hQ, fracSeminorm_translate]
    have he : (fun y i ↦ G i (y + x)) = F.toField := funext fun y ↦ (hf y).symm
    rw [he]
    rw [fracSeminorm_eq_centeredCube ⟨1 / 4, by constructor <;> norm_num⟩ F,
      centeredCubeEuclideanHsESeminorm_eq_scale_mul_pullbackToUnit]
    rfl
  have hbound := hunit (k - j).toNat G1 F.pullbackToUnit hF1
  rw [hl2, hgrad] at hbound
  rw [fracFullNorm, hfrac, ← mul_assoc]
  refine (add_le_add le_rfl (mul_le_mul' le_rfl hbound)).trans ?_
  exact frac_scale_arithmetic j L k hj hL C _ _ hC.le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end AZCondensed.Prelim
