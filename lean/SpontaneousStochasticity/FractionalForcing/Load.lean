module

public import Homogenization.Sobolev.Fractional.CenteredCubeEuclideanL2
public import Homogenization.Sobolev.Fractional.Definitions
public import Homogenization.Deterministic.CoarsePoincareRHS.Regularity
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.StandardOverlapComparison
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.OverlapCoordinateBridge
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Homogenization.Sobolev.Fractional.BesovLeGagliardo
import Homogenization.Sobolev.Fractional.CongruenceAE
import Homogenization.Besov.Duality.Definitions

/-! # The physical half-order force and the coarse-graining force -/

public section

namespace SpontaneousStochasticity.FractionalForcing

open Homogenization MeasureTheory
open Homogenization.Gagliardo
open scoped ENNReal

private theorem coordinate_kernel_sq_le {d : ℕ} [NeZero d] {j : ℤ}
    (F : CenteredCubeEuclideanL2Field d j) (i : Fin d) (z : Vec d × Vec d) :
    ‖gagliardoKernel (1 / 2) 2 (fun x => -F x i) z‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((d : ℝ) ^ ((d : ℝ) + 1)) *
        ENNReal.ofReal (euclideanNorm (F z.1 - F z.2) ^ 2 /
          euclideanDist z.1 z.2 ^ ((d : ℝ) + 1)) := by
  rcases z with ⟨x, y⟩
  let a := (d : ℝ) + 1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hnum : (F x i - F y i) ^ 2 ≤ ‖HilbertVec.ofVec (F x - F y)‖ ^ 2 := by
    rw [← euclideanNorm_eq_norm_ofVec, euclideanNorm_sq, vecNormSq, vecDot]
    simpa only [Pi.sub_apply, pow_two] using
      Finset.single_le_sum (f := fun k : Fin d => (F x k - F y k) * (F x k - F y k))
        (fun k _ => mul_self_nonneg (F x k - F y k)) (Finset.mem_univ i)
  rw [gagliardoKernel_apply, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
    (by norm_num), Real.rpow_two, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg dist_nonneg _), mul_pow, sq_abs,
    ← Real.rpow_mul_natCast dist_nonneg]
  have hexp : -kernelExponent d (1 / 2) 2 * (↑(2 : ℕ) : ℝ) = -a := by
    norm_num [kernelExponent, a]
    ring
  rw [hexp, neg_sub_neg, euclideanNorm_eq_norm_ofVec]
  change ENNReal.ofReal (dist x y ^ (-a) * (F y i - F x i) ^ 2) ≤
    ENNReal.ofReal ((d : ℝ) ^ a) *
      ENNReal.ofReal (‖HilbertVec.ofVec (F x - F y)‖ ^ 2 / euclideanDist x y ^ a)
  rw [show (F y i - F x i) ^ 2 = (F x i - F y i) ^ 2 by ring]
  by_cases hxy : x = y
  · subst y
    simp
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  have heucl : 0 < euclideanDist x y := hdist.trans_le (dist_le_euclideanDist x y)
  have hdenom : euclideanDist x y ^ a ≤ (d : ℝ) ^ a * dist x y ^ a := by
    rw [← Real.mul_rpow (Nat.cast_nonneg d) dist_nonneg]
    exact Real.rpow_le_rpow (euclideanDist_nonneg x y)
      (euclideanDist_le_dimension_mul_dist x y) ha
  rw [Real.rpow_neg hdist.le, ← div_eq_inv_mul,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg d) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hdist _)
    (Real.rpow_pos_of_pos heucl _)]
  calc
    _ ≤ ‖HilbertVec.ofVec (F x - F y)‖ ^ 2 *
        ((d : ℝ) ^ a * dist x y ^ a) :=
      mul_le_mul hnum hdenom (Real.rpow_nonneg (euclideanDist_nonneg x y) _) (sq_nonneg _)
    _ = _ := by ring

private theorem coordinate_half_partial_sq_le {d : ℕ} [NeZero d] {j : ℤ}
    (F : CenteredCubeEuclideanL2Field d j) (i : Fin d) (N : ℕ)
    (hF : MemLp (fun x => -F x i) 2 (normalizedCubeMeasure (originCube d j))) :
    ENNReal.ofReal
        (cubeBesovOverlapPartialSeminorm (originCube d j) (1 / 2) 2 2 N
          (fun x => -F x i) ^ 2) ≤
      (2 * 3 ^ d * ENNReal.ofReal ((d : ℝ) ^ ((d : ℝ) + 1))) *
        (∫⁻ z : Vec d × Vec d,
          ENNReal.ofReal (euclideanNorm (F z.1 - F z.2) ^ 2 /
            euclideanDist z.1 z.2 ^ ((d : ℝ) + 1))
          ∂gagliardoCubeMeasure (originCube d j)) := by
  let Q := originCube d j
  let f : Vec d → ℝ := fun x => -F x i
  let u := hF.aestronglyMeasurable.mk f
  have hum : Measurable u := hF.aestronglyMeasurable.measurable_mk
  have heu : f =ᵐ[cubeMeasure Q] u :=
    ae_normalizedCubeMeasure_iff.mp hF.aestronglyMeasurable.ae_eq_mk
  have hu : MemLp u 2 (normalizedCubeMeasure Q) :=
    (memLp_congr_ae hF.aestronglyMeasurable.ae_eq_mk).mp hF
  have hku : AEStronglyMeasurable (gagliardoKernel (1 / 2) 2 u) (gagliardoCubeMeasure Q) :=
    ((measurable_dist.pow measurable_const).smul
      ((hum.comp measurable_fst).sub (hum.comp measurable_snd))).aestronglyMeasurable
  have hkf : AEStronglyMeasurable (gagliardoKernel (1 / 2) 2 f) (gagliardoCubeMeasure Q) :=
    hku.congr (gagliardoKernel_congr_ae heu).symm
  have hs := ofReal_partialSeminorm_rpow_le_gagliardo Q (s := 1 / 2)
    (by norm_num) (p := 2) (by norm_num) (by norm_num) hum hu N
  rw [← overlap_partialSeminorm_congr_ae heu, ← cubeGagliardoESeminorm_congr_ae heu,
    ENNReal.toReal_ofNat, Real.rpow_two] at hs
  have hsq :
      (cubeGagliardoESeminorm Q (1 / 2) 2 f) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((d : ℝ) ^ ((d : ℝ) + 1)) *
          (∫⁻ z : Vec d × Vec d,
          ENNReal.ofReal (euclideanNorm (F z.1 - F z.2) ^ 2 /
            euclideanDist z.1 z.2 ^ ((d : ℝ) + 1))
          ∂gagliardoCubeMeasure (originCube d j)) := by
    rw [Internal.cubeGagliardoESeminorm_eq_lintegral (by norm_num) (by norm_num) hkf,
      ← ENNReal.rpow_mul, ENNReal.toReal_ofNat,
      show 1 / (2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (coordinate_kernel_sq_le F i)
  exact hs.trans ((mul_le_mul_right hsq _).trans_eq (mul_assoc _ _ _).symm)

/-- A finite physical half-order seminorm on the centered cube supplies the
Besov regularity for the weak load `-F`. The scale factor multiplies the
physical seminorm only once. -/
theorem exists_half_besov_bound_of_euclidean_force (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (F : CenteredCubeEuclideanL2Field d j),
      let E := (∫⁻ z : Vec d × Vec d,
          ENNReal.ofReal (euclideanNorm (F z.1 - F z.2) ^ 2 /
            euclideanDist z.1 z.2 ^ ((d : ℝ) + 1))
          ∂gagliardoCubeMeasure (originCube d j))
      E < ∞ →
      CubeVectorBesovHRegularity (originCube d j) (1 / 2) (fun x => -F x) ∧
        cubeBesovPositiveVectorSeminormTwo (originCube d j) (1 / 2) (fun x => -F x) ≤
          C * (3 : ℝ) ^ ((j : ℝ) / 2) *
            (E ^ ((2 : ℝ)⁻¹)).toReal := by
  let K : ℝ≥0∞ := 2 * 3 ^ d * ENNReal.ofReal ((d : ℝ) ^ ((d : ℝ) + 1))
  let C := Real.sqrt (3 ^ d : ℝ) * ((d : ℝ) * K.toReal ^ ((2 : ℝ)⁻¹))
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro j F E hF
  let Q := originCube d j
  let g : Vec d → Vec d := fun x => -F x
  let S := (E ^ ((2 : ℝ)⁻¹)).toReal
  have hL2 : MemLp (fun x => HilbertVec.ofVec (F x)) 2 (normalizedCubeMeasure Q) := by
    simpa only [Q, centeredCubeDomain,
      cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure] using F.euclideanMemL2
  have hg : MemLp g 2 (normalizedCubeMeasure Q) := by
    apply MemLp.of_eval
    intro i
    have hcoord : MemLp (fun x => F x i) 2 (normalizedCubeMeasure Q) := by
      simpa only [HilbertVec.ofVec, PiLp.toLp_apply] using hL2.eval_piLp i
    exact hcoord.neg
  have hK : K ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num))) ENNReal.ofReal_ne_top
  have hpartial (N : ℕ) (i : Fin d) :
      cubeBesovOverlapPartialSeminorm Q (1 / 2) 2 2 N (fun x => g x i) ≤
        K.toReal ^ ((2 : ℝ)⁻¹) * S := by
    let P := cubeBesovOverlapPartialSeminorm Q (1 / 2) 2 2 N (fun x => g x i)
    have hP : 0 ≤ P := cubeBesovOverlapPartialSeminorm_nonneg Q _ _ _ _ _
    have hsq : ENNReal.ofReal (P ^ 2) ≤ K * E :=
      coordinate_half_partial_sq_le F i N (hg.eval i)
    have hpow := ENNReal.rpow_le_rpow hsq (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg P) (by norm_num),
      ← Real.rpow_natCast_mul hP, show (↑(2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num,
      Real.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hpow
    have htop : K ^ ((2 : ℝ)⁻¹) * E ^ ((2 : ℝ)⁻¹) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF.ne)
    have hr := (ENNReal.ofReal_le_iff_le_toReal htop).1 hpow
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hr
    exact hr
  have hscale : cubeBesovScaleWeight (1 / 2) Q = ((3 : ℝ) ^ ((j : ℝ) / 2))⁻¹ := by
    rw [cubeBesovScaleWeight, cubeScaleFactor_originCube, ← Real.rpow_intCast_mul (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  let R := (3 : ℝ) ^ ((j : ℝ) / 2)
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hbound (N : ℕ) : cubeBesovPositiveVectorPartialSeminormTwo Q (1 / 2) N g ≤ C * R * S := by
    have hv := scaleWeight_mul_vectorPartialSeminorm_le_sum_coordinates Q (1 / 2) g N hg
    rw [hscale, inv_mul_le_iff₀ hR] at hv
    have hp : (∑ i : Fin d, cubeBesovOverlapPartialSeminorm Q (1 / 2) 2 2 N
        (fun x => g x i)) ≤ (d : ℝ) * (K.toReal ^ ((2 : ℝ)⁻¹) * S) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpartial N i)
    calc
      _ ≤ Real.sqrt (3 ^ d : ℝ) *
          cubeBesovOverlappingPositiveVectorPartialSeminormTwo Q (1 / 2) N g :=
        cubeBesovPositiveVectorPartialSeminormTwo_le_sqrt_three_pow_mul_overlapping Q _ N g
      _ ≤ Real.sqrt (3 ^ d : ℝ) * (R * ((d : ℝ) * (K.toReal ^ ((2 : ℝ)⁻¹) * S))) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hp hR.le))
          (Real.sqrt_nonneg _)
      _ = _ := by dsimp [C]; ring
  refine ⟨⟨hg, ⟨C * R * S, ?_⟩⟩, ?_⟩
  · rintro _ ⟨N, rfl⟩
    exact hbound N
  · exact (cubeBesovPositiveVectorSeminormTwo_le_of_partialBound Q _ g hbound).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 C) hR.le) ENNReal.toReal_nonneg

end SpontaneousStochasticity.FractionalForcing
