module

public import SpontaneousStochasticity.Reinsert.FractionalPairing
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingDefinitions
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
import Homogenization.Geometry.TriadicPartition
import Homogenization.Multiscale.NormalizedNorms
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Cancellation of the spatial scale in the diffusivity pairing -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory
open scoped ENNReal

private noncomputable abbrev quarter : FractionalOrder := ⟨1 / 4, by norm_num, by norm_num⟩

private theorem reinsertion_quarter_negative_depth {d : ℕ} (Q : TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) (j : ℕ) :
    cubeEuclideanNegativeBesovDepthEnergy Q quarter FiniteLpExponent.two F j ≤
      ENNReal.ofReal (cubeScaleFactor Q ^ (1 / 2 : ℝ) *
        (cubeBesovNegativeVectorDepthSeminorm Q (1 / 4) F.toField j) ^ 2) := by
  let D := descendantsAtDepth Q j
  have hD : descendantsAtScale Q (Q.scale - (j : ℤ)) = D := by
    rw [descendantsAtScale_eq_descendantsAtDepth Q (by omega), sub_sub_cancel]
    simp only [Int.toNat_natCast, D]
  have hpow :
      (3 : ℝ) ^ ((1 / 4 : ℝ) * 2 * (((Q.scale - (j : ℤ) : ℤ) : ℝ))) =
      cubeScaleFactor Q ^ (1 / 2 : ℝ) * ((3 : ℝ) ^ (-(1 / 4 : ℝ) * j)) ^ 2 := by
    unfold cubeScaleFactor
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    push_cast
    ring
  unfold cubeEuclideanNegativeBesovDepthEnergy cubeBesovNegativeVectorDepthSeminorm
  simp only [FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat]
  let f (R : TriadicCube d) := ENNReal.ofReal ‖cubeAverageVec R F.toField‖ ^ (2 : ℝ)
  have he (E : Finset (TriadicCube d)) : (∑ x ∈ E.attach, f x.1) = ∑ x ∈ E, f x :=
    Finset.sum_attach E f
  change _ * _ * (∑ x ∈ (descendantsAtScale Q (Q.scale - (j : ℤ))).attach, f x.1) ≤ _
  rw [he, hD]
  change ENNReal.ofReal ((3 : ℝ) ^ ((1 / 4 : ℝ) * 2 * (((Q.scale - (j : ℤ) : ℤ) : ℝ)))) * _ * _ ≤ _
  rw [hpow, mul_pow, Real.sq_sqrt (cubeBesovNegativeVectorDepthAverage_nonneg _ _ _),
    cubeBesovNegativeVectorDepthAverage, descendantsAverage]
  change _ ≤ ENNReal.ofReal (cubeScaleFactor Q ^ (1 / 2 : ℝ) *
    (((3 : ℝ) ^ (-(1 / 4 : ℝ) * j)) ^ 2 *
      ((D.card : ℝ)⁻¹ * ∑ R ∈ D, vecNormSq (cubeAverageVec R F.toField))))
  have hcard : 0 < (D.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (descendantsAtDepth_nonempty Q j))
  have hr : 0 < cubeScaleFactor Q := by unfold cubeScaleFactor; positivity
  conv_rhs =>
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (inv_nonneg.mpr hcard.le),
      ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => vecNormSq_nonneg _)]
  conv_lhs => rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  simp only [← mul_assoc]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro R _
  unfold f
  have hsq := HilbertVec.norm_sq_eq_vecDot (HilbertVec.ofVec (cubeAverageVec R F.toField))
  rw [HilbertVec.toVec_ofVec] at hsq
  change _ = vecNormSq (cubeAverageVec R F.toField) at hsq
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two, ← hsq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (HilbertVec.norm_le_norm_ofVec _) 2)

private theorem reinsertion_quarter_negative_normalization {d : ℕ} (Q : TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) {B : ℝ} (hB : 0 ≤ B)
    (hN : ∀ N, cubeBesovNegativeVectorPartialSeminormTwo Q (1 / 4) N F.toField ≤ B) :
    cubeEuclideanNegativeBesovESeminorm Q quarter FiniteLpExponent.two F ≤
      ENNReal.ofReal (cubeScaleFactor Q ^ (1 / 4 : ℝ)) * ENNReal.ofReal B := by
  let r := cubeScaleFactor Q
  have hr : 0 < r := by dsimp only [r, cubeScaleFactor]; positivity
  have hsum : (∑' j, cubeEuclideanNegativeBesovDepthEnergy Q quarter FiniteLpExponent.two F j) ≤
      ENNReal.ofReal (r ^ (1 / 2 : ℝ) * B ^ 2) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    let a (j : ℕ) := (cubeBesovNegativeVectorDepthSeminorm Q (1 / 4) F.toField j) ^ 2
    have ha (j : ℕ) : 0 ≤ a j := sq_nonneg _
    have hs : ∑ j ∈ Finset.range N, a j ≤ B ^ 2 := by
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (∑ j ∈ Finset.range (N + 1), a j))
        (hN N) 2
      change Real.sqrt (∑ j ∈ Finset.range (N + 1), a j) ^ 2 ≤ B ^ 2 at hh
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => ha i)] at hh
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        (fun i _ _ => ha i)).trans hh
    calc
      _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (r ^ (1 / 2 : ℝ) * a j) :=
        Finset.sum_le_sum fun j _ => reinsertion_quarter_negative_depth Q F j
      _ = ENNReal.ofReal (r ^ (1 / 2 : ℝ) * ∑ j ∈ Finset.range N, a j) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
          (fun i _ => mul_nonneg (Real.rpow_nonneg hr.le _) (ha i))]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hr.le _))
  rw [cubeEuclideanNegativeBesovESeminorm_eq_tsum_depthEnergy,
    FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow hsum (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    Real.mul_rpow (Real.rpow_nonneg hr.le _) (sq_nonneg B),
    ← Real.rpow_mul hr.le, show (1 / 2 : ℝ) * 2⁻¹ = 1 / 4 by norm_num,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hB,
    ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]

private theorem reinsertion_quarter_full_norm {d : ℕ} (Q : TriadicCube d) {G : Vec d → Vec d}
    (hG : MemCubeEuclideanFullWsp Q quarter FiniteLpExponent.two G) :
    ENNReal.ofReal (cubeScaleFactor Q ^ (1 / 4 : ℝ)) *
      cubeEuclideanWspFullENorm Q quarter FiniteLpExponent.two G ≤
      eLpNorm (fun x => HilbertVec.ofVec (G x)) 2 (normalizedCubeMeasure Q) +
        ENNReal.ofReal (cubeScaleFactor Q ^ (1 / 4 : ℝ)) *
          cubeEuclideanWspESeminorm Q quarter FiniteLpExponent.two G := by
  let r := cubeScaleFactor Q
  let L := eLpNorm (fun x => HilbertVec.ofVec (G x)) 2 (normalizedCubeMeasure Q)
  let H := cubeEuclideanWspESeminorm Q quarter FiniteLpExponent.two G
  have hr : 0 < r := by dsimp only [r, cubeScaleFactor]; positivity
  have he : (cubeBoundedMeasurableDomain Q).normalizedEuclideanLpENorm 2 G = L := by
    rw [BoundedMeasurableDomain.normalizedEuclideanLpENorm, BoundedMeasurableDomain.normalizedLpENorm,
      cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
    simp only [euclideanNorm_eq_norm_ofVec]
    exact eLpNorm_norm _ hG.1.aestronglyMeasurable
  rw [cubeEuclideanWspFullENorm, cubeEuclideanWspScalePowerWeight,
    FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat, he]
  change ENNReal.ofReal (r ^ (1 / 4 : ℝ)) * ((ENNReal.ofReal r) ^ (-(1 / 4 : ℝ) * 2) *
    L ^ (2 : ℝ) + H ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) ≤ _
  refine (mul_le_mul_right (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num only [show (-(1 / 4 : ℝ) * 2) * 2⁻¹ = -(1 / 4) by norm_num,
    show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one]
  rw [ENNReal.ofReal_rpow_of_pos hr, mul_add, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, add_neg_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- At exponent (1/4), the running-scale duality bound pairs the
note-normalized negative gradient with the normalized (L^2) plus scaled
fractional norm of the load. -/
theorem reinsertion_quarter_normalized_duality {d : ℕ} (Q : TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) (G : Vec d → Vec d) (B : ℝ) :
    let s : FractionalOrder := ⟨1 / 4, by norm_num, by norm_num⟩
    MemCubeEuclideanFullWsp Q s FiniteLpExponent.two G → 0 ≤ B →
    (∀ N, cubeBesovNegativeVectorPartialSeminormTwo Q (1 / 4) N F.toField ≤ B) →
    ENNReal.ofReal |∫ x, vecDot (F.toField x) (G x) ∂normalizedCubeMeasure Q| ≤
      cubeEuclideanNegativeWspSmoothDualBesovConstant d * ENNReal.ofReal B *
        (eLpNorm (fun x => HilbertVec.ofVec (G x)) 2 (normalizedCubeMeasure Q) +
          ENNReal.ofReal (cubeScaleFactor Q ^ (1 / 4 : ℝ)) *
            cubeEuclideanWspESeminorm Q s FiniteLpExponent.two G) := by
  intro s hG hB hN
  let test : CubeEuclideanWspL2Field Q quarter FiniteLpExponent.two :=
    ⟨⟨⟨G, hG.1⟩, hG.2⟩, hG.1⟩
  have hd := reinsertion_quarter_pairing_le_negative_besov Q F test
  change _ ≤ cubeEuclideanNegativeWspSmoothDualBesovConstant d *
    cubeEuclideanNegativeBesovESeminorm Q quarter FiniteLpExponent.two F *
      cubeEuclideanWspFullENorm Q quarter FiniteLpExponent.two G at hd
  refine hd.trans ?_
  calc
    _ ≤ cubeEuclideanNegativeWspSmoothDualBesovConstant d *
        (ENNReal.ofReal (cubeScaleFactor Q ^ (1 / 4 : ℝ)) * ENNReal.ofReal B) *
          cubeEuclideanWspFullENorm Q s FiniteLpExponent.two G :=
      mul_le_mul_left (mul_le_mul_right (reinsertion_quarter_negative_normalization Q F hB hN) _) _
    _ = (cubeEuclideanNegativeWspSmoothDualBesovConstant d * ENNReal.ofReal B) *
        (ENNReal.ofReal (cubeScaleFactor Q ^ (1 / 4 : ℝ)) *
          cubeEuclideanWspFullENorm Q s FiniteLpExponent.two G) := by ac_rfl
    _ ≤ _ := mul_le_mul_right (reinsertion_quarter_full_norm Q hG) _

end SpontaneousStochasticity.Reinsert
