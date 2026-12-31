module

public import AZCondensed.Frozen.Defs.cube
public import Homogenization.Ambient.Euclidean
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
import Homogenization.Sobolev.Fractional.EuclideanWsp
import Homogenization.Book.Ch03.ABK26.NegativeBesov
import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualBesovBound
import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualFieldPairing
import Homogenization.Book.Ch03.ABK26.FluxComparisonDefinitions
import Homogenization.Sobolev.Foundations.HodgeCubeBridge
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.Basic

/-! # Local fractional pairing on a translated cube

The full fractional norm controls the pairing through the smooth-dual Besov
estimate. The running-scale sum includes the contribution of the cube itself.

Adapted from `AnomalousScaling/Prelim/HomogDet/CompareNorms.lean`. Adapted from
`AnomalousScaling/Prelim/HomogJ/Duality.lean`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal Pointwise

namespace AZCondensed.Necas

variable {d : ℕ}

private theorem cube_eq_translateSet (z : Vec d) (L : ℤ) :
    cube z L = translateSet z (openCubeSet (originCube d L)) := by
  rw [cube]
  ext x
  change (∃ y ∈ openCubeSet (originCube d L), z + y = x) ↔
    ∃ y ∈ openCubeSet (originCube d L), x = y + z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, add_comm _ _⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, add_comm _ _⟩

private theorem cubeAverage_eq_open (Q : TriadicCube d) (f : Vec d → ℝ) :
    cubeAverage Q f = volumeAverage (openCubeSet Q) f := by
  simp [cubeAverage, volumeAverage, volume_openCubeSet_eq_volume_cubeSet,
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]

private theorem normalizedCubeMeasure_eq_open (Q : TriadicCube d) :
    normalizedCubeMeasure Q = (volume (openCubeSet Q))⁻¹ • volume.restrict (openCubeSet Q) := by
  have hvol : volume (openCubeSet Q) = ENNReal.ofReal (cubeVolume Q) := by
    rw [← ENNReal.ofReal_toReal (volume_openCubeSet_lt_top Q).ne, volume_openCubeSet_toReal]
  rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet,
    hvol, ENNReal.ofReal_inv_of_pos (cubeVolume_pos Q)]

private theorem normalizedL2_eq (Q : TriadicCube d) (z : Vec d) (G : Vec d → Vec d)
    (hG : MemVectorL2 (openCubeSet Q) (fun y => G (y + z))) :
    (cubeBoundedMeasurableDomain Q).normalizedEuclideanLpENorm 2 (fun y => G (y + z)) =
      ENNReal.ofReal (normalizedL2On (translateSet z (openCubeSet Q)) (fun y => euclideanNorm (G y))) := by
  have hm := ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hG
  change eLpNorm (fun y => euclideanNorm (G (y + z))) 2
    (cubeBoundedMeasurableDomain Q).normalizedVolume = _
  rw [cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
  simp only [euclideanNorm_eq_norm_ofVec]
  rw [eLpNorm_norm _ hm.aestronglyMeasurable,
    hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    normalizedL2On, Homogenization.Book.Ch01.volumeAverage_translateSet_eq_comp_addRight,
    ← cubeAverage_eq_open, cubeAverage_eq_integral_normalizedCubeMeasure, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]

private theorem kernel_aestronglyMeasurable {Q : TriadicCube d} (s : FractionalOrder)
    {g : Vec d → Vec d} (hg : MemVectorL2 (openCubeSet Q) g) :
    AEStronglyMeasurable (cubeEuclideanWspKernel s FiniteLpExponent.two g)
      (Gagliardo.gagliardoCubeMeasure Q) := by
  have hgm : AEStronglyMeasurable (fun y => HilbertVec.ofVec (g y)) (cubeMeasure Q) := by
    rw [cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q]
    exact (memHilbertVectorL2_hilbertifyVecField hg).aestronglyMeasurable
  have hnm := (ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hg).aestronglyMeasurable
  have : IsFiniteMeasure (cubeMeasure Q) := ⟨(cubeMeasure_apply_univ_ne_top Q).lt_top⟩
  have hdist : Measurable fun z : Vec d × Vec d => euclideanDist z.1 z.2 := by
    unfold euclideanDist euclideanNorm vecNormSq vecDot
    fun_prop
  exact (hdist.pow_const _).aestronglyMeasurable.smul
    ((hnm.comp_fst (ν := cubeMeasure Q)).sub (hgm.comp_snd (μ := normalizedCubeMeasure Q)))

private theorem wsp_seminorm_eq (Q : TriadicCube d) (z : Vec d) (s : FractionalOrder)
    (G : Vec d → Vec d) (hg : MemVectorL2 (openCubeSet Q) (fun y => G (y + z))) :
    cubeEuclideanWspESeminorm Q s FiniteLpExponent.two (fun y => G (y + z)) =
      ((volume (translateSet z (openCubeSet Q)))⁻¹ * ∫⁻ x in translateSet z (openCubeSet Q),
        ∫⁻ y in translateSet z (openCubeSet Q), ENNReal.ofReal (vecNormSq (G x - G y)) *
          ENNReal.ofReal (euclideanDist x y) ^ (-((d : ℝ) + 2 * s.1))) ^ (1 / 2 : ℝ) := by
  let g := fun y => G (y + z)
  have : IsFiniteMeasure (cubeMeasure Q) := ⟨(cubeMeasure_apply_univ_ne_top Q).lt_top⟩
  have hk := kernel_aestronglyMeasurable s hg
  have hpt : ∀ x y, ‖cubeEuclideanWspKernel s FiniteLpExponent.two g (x, y)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (vecNormSq (g x - g y)) *
        ENNReal.ofReal (euclideanDist x y) ^ (-((d : ℝ) + 2 * s.1)) := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · simp [cubeEuclideanWspKernel_apply, vecNormSq, vecDot]
    have hp : 0 < euclideanDist x y := (euclideanDist_nonneg _ _).lt_of_ne
      (fun h => hxy (euclideanDist_eq_zero_iff.mp h.symm))
    rw [← ofReal_norm, norm_cubeEuclideanWspKernel, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hp.le _) (euclideanNorm_nonneg _)) (by norm_num),
      ENNReal.ofReal_rpow_of_pos hp, ← ENNReal.ofReal_mul (vecNormSq_nonneg _)]
    congr 1
    rw [FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat,
      Real.mul_rpow (Real.rpow_nonneg hp.le _) (euclideanNorm_nonneg _),
      ← Real.rpow_mul hp.le, Real.rpow_two, euclideanNorm_sq, mul_comm]
    congr 2
    ring
  rw [cubeEuclideanWspESeminorm_eq_lintegral Q s _ _ hk, FiniteLpExponent.two_exponent,
    ENNReal.toReal_ofNat, Gagliardo.gagliardoCubeMeasure,
    lintegral_prod _ (hk.enorm.pow_const _), normalizedCubeMeasure_eq_open,
    lintegral_smul_measure, smul_eq_mul]
  simp only [cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hmp := measurePreserving_addRight_restrict_translateSet z (openCubeSet Q)
  have hemb := measurableEmbedding_addRight z
  rw [volume_translateSet_eq, ← hmp.lintegral_comp_emb hemb]
  refine congrArg (fun t => (_ * t) ^ (1 / 2 : ℝ)) (lintegral_congr fun x => ?_)
  rw [← hmp.lintegral_comp_emb hemb]
  exact lintegral_congr fun y => by
    rw [euclideanDist_add_right]
    exact hpt x y

private theorem negativeBesov_le (Q : TriadicCube d) (s : FractionalOrder)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) :
    ABK26.cubeEuclideanNegativeBesovESeminorm Q s FiniteLpExponent.two F ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s.1 * (Q.scale : ℝ))) *
        (∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-2 * s.1 * j)) *
          ENNReal.ofReal (cubeBesovNegativeVectorDepthAverage Q F.toField j)) ^ (1 / 2 : ℝ) := by
  classical
  let A := ENNReal.ofReal ((3 : ℝ) ^ (s.1 * (Q.scale : ℝ)))
  rw [ABK26.cubeEuclideanNegativeBesovESeminorm_eq_tsum_depthEnergy,
    FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat, ← one_div]
  calc
    _ ≤ (∑' j : ℕ, A ^ 2 * (ENNReal.ofReal ((3 : ℝ) ^ (-2 * s.1 * j)) *
        ENNReal.ofReal (cubeBesovNegativeVectorDepthAverage Q F.toField j))) ^ (1 / 2 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply ENNReal.tsum_le_tsum
      intro j
      have hd : descendantsAtScale Q (Q.scale - (j : ℤ)) = descendantsAtDepth Q j := by
        rw [descendantsAtScale_eq_descendantsAtDepth Q (by omega)]
        congr 1
        omega
      have hcard : (0 : ℝ) < (descendantsAtDepth Q j).card :=
        Nat.cast_pos.2 (Finset.card_pos.2 (descendantsAtDepth_nonempty _ _))
      have hw : ENNReal.ofReal ((3 : ℝ) ^ (s.1 * 2 * ((Q.scale - (j : ℤ) : ℤ) : ℝ))) =
          A ^ 2 * ENNReal.ofReal ((3 : ℝ) ^ (-2 * s.1 * j)) := by
        simp only [A]
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2
        push_cast
        ring
      unfold ABK26.cubeEuclideanNegativeBesovDepthEnergy cubeBesovNegativeVectorDepthAverage descendantsAverage
      rw [FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat, hd]
      change ENNReal.ofReal ((3 : ℝ) ^ (s.1 * 2 * ((Q.scale - (j : ℤ) : ℤ) : ℝ))) * _ * _ ≤ _
      rw [hw, Finset.sum_attach (descendantsAtDepth Q j) (fun P => ENNReal.ofReal ‖cubeAverageVec P F.toField‖ ^ (2 : ℝ)),
        ENNReal.ofReal_mul (inv_nonneg.2 hcard.le), ENNReal.ofReal_inv_of_pos hcard,
        ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => vecNormSq_nonneg _]
      simp only [mul_assoc]
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
      exact Finset.sum_le_sum fun P _ => by
        rw [ofReal_norm]
        exact Homogenization.enorm_rpow_two_le_ofReal_vecNormSq _
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num [A]

private theorem fullENorm_le_sum (Q : TriadicCube d) (s : FractionalOrder)
    (G : CubeEuclideanWspField Q s FiniteLpExponent.two) :
    cubeEuclideanWspFullENorm Q s FiniteLpExponent.two G.toField ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-s.1 * (Q.scale : ℝ))) *
        (cubeBoundedMeasurableDomain Q).normalizedEuclideanLpENorm 2 G.toField +
          cubeEuclideanWspESeminorm Q s FiniteLpExponent.two G.toField := by
  let A := ENNReal.ofReal ((3 : ℝ) ^ (-s.1 * (Q.scale : ℝ))) *
    (cubeBoundedMeasurableDomain Q).normalizedEuclideanLpENorm 2 G.toField
  let B := cubeEuclideanWspESeminorm Q s FiniteLpExponent.two G.toField
  have hw : cubeEuclideanWspScalePowerWeight Q s FiniteLpExponent.two =
      ENNReal.ofReal ((3 : ℝ) ^ (-s.1 * (Q.scale : ℝ))) ^ 2 := by
    have hp : 0 < cubeScaleFactor Q := by
      rw [cubeScaleFactor]
      positivity
    rw [cubeEuclideanWspScalePowerWeight, FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_pos hp,
      ← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
    congr 1
    rw [cubeScaleFactor, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [cubeEuclideanWspFullENorm, hw, FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat,
    ENNReal.rpow_two, ENNReal.rpow_two, ← mul_pow]
  change (A ^ 2 + B ^ 2) ^ (2 : ℝ)⁻¹ ≤ A + B
  apply (ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) (by norm_num)).mp
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
    ENNReal.rpow_two, add_sq]
  calc A ^ 2 + B ^ 2 ≤ A ^ 2 + B ^ 2 + 2 * A * B := by
         exact le_self_add
    _ = _ := by ac_rfl

/-- Lemma 3.2 (local pairing). The local pairing of an L² field with an H¹/⁴ field on any cube is
bounded by the running-scale negative Besov norm times the full fractional norm. -/
theorem exists_abs_local_pairing_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (L : ℤ) (F G : Vec d → Vec d),
      MemVectorL2 (cube z L) F → MemVectorL2 (cube z L) G →
      let H := ((volume (cube z L))⁻¹ * ∫⁻ x in cube z L, ∫⁻ y in cube z L,
        ENNReal.ofReal (vecNormSq (G x - G y)) * ENNReal.ofReal (euclideanDist x y) ^
          (-((d : ℝ) + 2 * (1 / 4 : ℝ)))) ^ (1 / 2 : ℝ)
      H ≠ ∞ →
      ENNReal.ofReal |volumeAverage (cube z L) (fun y => vecDot (F y) (G y))| ≤
        ENNReal.ofReal C * ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) *
          (ENNReal.ofReal ((3 : ℝ) ^ ((1 / 4 : ℝ) * (L : ℝ))) *
            (∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-2 * (1 / 4 : ℝ) * j)) *
              ENNReal.ofReal (cubeBesovNegativeVectorDepthAverage (originCube d L)
                (fun y => F (y + z)) j)) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (normalizedL2On (cube z L) (fun y => euclideanNorm (G y))) +
            ENNReal.ofReal ((3 : ℝ) ^ ((L : ℝ) / 4)) * H) := by
  classical
  let C := cubeEuclideanNegativeWspSmoothDualBesovConstant d
  have hC : C ≠ ∞ := (cubeEuclideanNegativeWspSmoothDualBesovConstant_lt_top d).ne
  refine ⟨C.toReal + 1, by positivity, ?_⟩
  intro z L F G hF hG H hH
  let Q := originCube d L
  let s : FractionalOrder := ⟨1 / 4, by norm_num, by norm_num⟩
  have hF' := memVectorL2_comp_addRight_of_memVectorL2_translateSet
    (U := openCubeSet Q) (z := z) (by rwa [← cube_eq_translateSet] :
      MemVectorL2 (translateSet z (openCubeSet Q)) F)
  have hG' := memVectorL2_comp_addRight_of_memVectorL2_translateSet
    (U := openCubeSet Q) (z := z) (by rwa [← cube_eq_translateSet] :
      MemVectorL2 (translateSet z (openCubeSet Q)) G)
  have hsemi : cubeEuclideanWspESeminorm Q s FiniteLpExponent.two (fun y => G (y + z)) = H := by
    rw [wsp_seminorm_eq Q z s G hG', ← cube_eq_translateSet]
  have hW : MemCubeEuclideanWsp Q s FiniteLpExponent.two (fun y => G (y + z)) :=
    memCubeEuclideanWsp_iff.2 ⟨kernel_aestronglyMeasurable s hG', by rw [hsemi]; exact hH.lt_top⟩
  let F' : CubeEuclideanLpField Q FiniteLpExponent.two :=
    ⟨_, ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hF'⟩
  let G' : CubeEuclideanWspL2Field Q s FiniteLpExponent.two :=
    { toField := _
      euclideanMemLp := ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hG'
      euclideanMemWsp := hW
      euclideanMemL2 := ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hG' }
  have hpair : ENNReal.ofReal |cubeEuclideanNormalizedFieldPairing F' G'| ≤
      cubeEuclideanNegativeWspSmoothDualENorm Q s FiniteLpExponent.two F' *
        cubeEuclideanWspFullENorm Q s FiniteLpExponent.two G'.toField := by
    have H := @ennreal_ofReal_abs_cubeEuclideanNormalizedFieldPairing_le d Q s
      FiniteLpExponent.two F'
    rw [FiniteLpExponent.conjugate_two] at H
    exact H G'
  have hmean : cubeEuclideanNormalizedFieldPairing F' G' =
      volumeAverage (cube z L) (fun y => vecDot (F y) (G y)) := by
    rw [cubeEuclideanNormalizedFieldPairing, ← cubeAverage_eq_integral_normalizedCubeMeasure,
      cubeAverage_eq_open, cube_eq_translateSet, Homogenization.Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]
  have hdual := cubeEuclideanNegativeWspSmoothDualENorm_le_cubeEuclideanNegativeBesovESeminorm d Q s
    FiniteLpExponent.two F'
  have hB := negativeBesov_le Q s F'
  have hCd : C ≤ ENNReal.ofReal (C.toReal + 1) :=
    (le_of_eq (ENNReal.ofReal_toReal hC).symm).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hnorm := normalizedL2_eq Q z G hG'
  rw [← cube_eq_translateSet] at hnorm
  have hfull := fullENorm_le_sum Q s G'.toCubeEuclideanWspField
  change _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 4 : ℝ) * L)) *
    (cubeBoundedMeasurableDomain Q).normalizedEuclideanLpENorm 2 (fun y => G (y + z)) +
      cubeEuclideanWspESeminorm Q s FiniteLpExponent.two (fun y => G (y + z)) at hfull
  rw [hnorm, hsemi, show -(1 / 4 : ℝ) * L = -(L : ℝ) / 4 by ring] at hfull
  have h3 : ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) *
      ENNReal.ofReal ((3 : ℝ) ^ ((L : ℝ) / 4)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
    ring_nf
    simp
  have hfull' : cubeEuclideanWspFullENorm Q s FiniteLpExponent.two G'.toField ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) *
        (ENNReal.ofReal (normalizedL2On (cube z L) (fun y => euclideanNorm (G y))) +
          ENNReal.ofReal ((3 : ℝ) ^ ((L : ℝ) / 4)) * H) := by
    rw [mul_add, ← mul_assoc, h3, one_mul]
    exact hfull
  have hB' : ABK26.cubeEuclideanNegativeBesovESeminorm Q s FiniteLpExponent.two F' ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((1 / 4 : ℝ) * (L : ℝ))) *
        (∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-2 * (1 / 4 : ℝ) * j)) *
          ENNReal.ofReal (cubeBesovNegativeVectorDepthAverage Q (fun y => F (y + z)) j)) ^ (1 / 2 : ℝ) := hB
  rw [hmean] at hpair
  refine hpair.trans (mul_le_mul' (hdual.trans (mul_le_mul' hCd hB')) hfull') |>.trans_eq ?_
  ac_rfl

end AZCondensed.Necas
