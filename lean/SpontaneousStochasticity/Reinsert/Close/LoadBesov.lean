module

public import SpontaneousStochasticity.Radial.PhysicalComparison
public import Algsuperdiff.Section4.Provider.ExcessDecay.BesovBridge
import Homogenization.Sobolev.Fractional.EuclideanGagliardoCoordinateBridgeP

/-! # The fractional load in the forced Caccioppoli carrier -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch03 MeasureTheory Radial FractionalNecas
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

private theorem reinsertion_load_kernel_comparison {d : ℕ} [NeZero d] (s : FractionalOrder)
    (g : Vec d → Vec d) (x : Vec d × Vec d) :
    ‖Gagliardo.gagliardoKernel s.1 2 g x‖ ≤
      (d : ℝ) ^ (s.1 + (d : ℝ) / 2) * ‖cubeEuclideanWspKernel s FiniteLpExponent.two g x‖ := by
  let a := s.1 + (d : ℝ) / 2
  have ha : 0 ≤ a := add_nonneg s.2.1.le (by positivity)
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  by_cases hx : x.1 = x.2
  · simp [Gagliardo.gagliardoKernel, cubeEuclideanWspKernel_apply, hx]
  have hD : 0 < dist x.1 x.2 := dist_pos.mpr hx
  have hE : 0 < euclideanDist x.1 x.2 := by
    exact (euclideanDist_nonneg _ _).lt_of_ne (Ne.symm (mt euclideanDist_eq_zero_iff.mp hx))
  have hED : euclideanDist x.1 x.2 ≤ d * dist x.1 x.2 := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec, dist_eq_norm]
    exact HilbertVec.norm_ofVec_le_mul_norm _
  have hsc : dist x.1 x.2 ^ (-a) ≤ (d : ℝ) ^ a * euclideanDist x.1 x.2 ^ (-a) := by
    have H := Real.rpow_le_rpow hE.le hED ha
    rw [Real.mul_rpow hd.le hD.le] at H
    rw [Real.rpow_neg hD.le, Real.rpow_neg hE.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hE _)).2
    exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hD _)).2 (by simpa only [mul_comm] using H)
  rw [Gagliardo.gagliardoKernel_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _),
    norm_cubeEuclideanWspKernel, FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat]
  change dist x.1 x.2 ^ (-a) * ‖g x.1 - g x.2‖ ≤
    (d : ℝ) ^ a * (euclideanDist x.1 x.2 ^ (-a) * euclideanNorm (g x.1 - g x.2))
  rw [← mul_assoc, euclideanNorm_eq_norm_ofVec]
  exact mul_le_mul hsc (HilbertVec.norm_le_norm_ofVec _) (norm_nonneg _) (by positivity)

private theorem reinsertion_cacc_kernel_aestronglyMeasurable {d : ℕ} {Q : TriadicCube d}
    (s : FractionalOrder) (g : Vec d → Vec d)
    (h : MemCubeEuclideanWsp Q s FiniteLpExponent.two g) :
    AEStronglyMeasurable (Gagliardo.gagliardoKernel s.1 2 g) (Gagliardo.gagliardoCubeMeasure Q) := by
  let a := s.1 + (d : ℝ) / 2
  let K := cubeEuclideanWspKernel s FiniteLpExponent.two g
  let q (x : Vec d × Vec d) := dist x.1 x.2 ^ (-a) /
    euclideanDist x.1 x.2 ^ (-a)
  have hE : Continuous (fun x : Vec d × Vec d => euclideanDist x.1 x.2) := by
    simp only [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact ((HilbertVec.ofVecL d).continuous.comp (continuous_fst.sub continuous_snd)).norm
  have hq : Measurable q := (measurable_fst.dist measurable_snd).pow_const (-a) |>.div (hE.measurable.pow_const (-a))
  have hk : AEStronglyMeasurable K (Gagliardo.gagliardoCubeMeasure Q) := h.aestronglyMeasurable
  have hK := (HilbertVec.continuousLinearEquivVec d).continuous.comp_aestronglyMeasurable hk
  suffices he : Gagliardo.gagliardoKernel s.1 2 g = fun x => q x • (K x).toVec by
    rw [he]
    exact hq.aestronglyMeasurable.smul hK
  funext x
  by_cases hxy : x.1 = x.2
  · simp [Gagliardo.gagliardoKernel, K, hxy, show HilbertVec.toVec (0 : HilbertVec d) = 0 from
      (HilbertVec.continuousLinearEquivVec d).map_zero]
  have hpos : 0 < euclideanDist x.1 x.2 := by
    exact (euclideanDist_nonneg _ _).lt_of_ne (Ne.symm (mt euclideanDist_eq_zero_iff.mp hxy))
  rw [Gagliardo.gagliardoKernel_apply]
  change dist x.1 x.2 ^ (-a) • (g x.1 - g x.2) =
    q x • ((HilbertVec.continuousLinearEquivVec d) (K x))
  rw [show K x = euclideanDist x.1 x.2 ^ (-a) • HilbertVec.ofVec (g x.1 - g x.2) by
    simp only [K, cubeEuclideanWspKernel_apply, FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat, a],
    map_smul, smul_smul]
  change _ = _ • (HilbertVec.ofVec (g x.1 - g x.2)).toVec
  rw [HilbertVec.toVec_ofVec, show q x * euclideanDist x.1 x.2 ^ (-a) = dist x.1 x.2 ^ (-a) by
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos _).ne']

/-- Translating and negating the physical fractional load gives the
CoarseGraining force datum, with its scaled Besov norm controlled by
the physical seminorm. -/
theorem reinsertion_caccioppoli_load_besov {d : ℕ} [NeZero d] (z : Vec d) (j : ℤ)
    (g : Vec d → Vec d) :
    let s : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
    let r := (3 : ℝ) ^ j
    let Q := originCube d j
    let Qp := openCube z r
    let η := necasCubeMeasure z r
    let gs := fun x => -g (x + z)
    MemLp (fun x => HilbertVec.ofVec (g x)) 2 η →
    MemLp (cubeEuclideanWspKernel s FiniteLpExponent.two g) 2 ((η.prod (volume.restrict Qp))) →
    ForceBesovRegularity Q (3 / 8) gs ∧
      ENNReal.ofReal (scaleNormalizedPositiveBesovVectorSeminormTwo Q (3 / 8) gs) ≤
        ENNReal.ofReal (besovGagliardoConstant d * (d : ℝ) ^ (3 / 8 + (d : ℝ) / 2)) *
          ENNReal.ofReal ((3 : ℝ) ^ (3 / 8 * (j : ℝ))) *
          eLpNorm (cubeEuclideanWspKernel s FiniteLpExponent.two g) 2 (η.prod (volume.restrict Qp)) := by
  intro s r Q Qp η gs hg hgs
  let f := fun x => g (x + z)
  have h := radial_physical_load_centered z j s hg hgs
  have hL : MemLp f 2 (normalizedCubeMeasure Q) := by
    have hg' : MemLp (fun x => HilbertVec.ofVec (f x)) 2 (normalizedCubeMeasure Q) := h.1
    exact (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' hg'
  have hW : MemCubeEuclideanWsp Q s FiniteLpExponent.two f := h.2
  let K := (d : ℝ) ^ (s.1 + (d : ℝ) / 2)
  have hK : 0 ≤ K := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hm := reinsertion_cacc_kernel_aestronglyMeasurable s f hW
  have hn := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := 2) (c := K) hm
    (Filter.Eventually.of_forall (reinsertion_load_kernel_comparison s f))
  have he : Gagliardo.MemWsp Q (3 / 8) 2 f :=
    memLp_iff.mpr (hn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW.eSeminorm_lt_top))
  have hB := forceBesovRegularity_of_memWsp Q gs (by norm_num : 0 < (3 / 8 : ℝ))
    (by norm_num) hL.neg he.neg
  refine ⟨hB, ?_⟩
  have hbn := scaleNormalizedPositiveBesovVectorSeminormTwo_le_gagliardo Q gs
    (by norm_num : 0 < (3 / 8 : ℝ)) (by norm_num) hL.neg he.neg
  refine (ENNReal.ofReal_le_ofReal hbn).trans ?_
  have hge : Gagliardo.cubeGagliardoESeminorm Q (3 / 8) 2 gs =
      Gagliardo.cubeGagliardoESeminorm Q (3 / 8) 2 f := Gagliardo.cubeGagliardoESeminorm_neg Q _ _ _
  rw [hge, ENNReal.ofReal_mul (mul_nonneg (besovGagliardoConstant_nonneg d)
      (cubeBesovScaleWeight_nonneg _ _)), ENNReal.ofReal_mul (besovGagliardoConstant_nonneg d),
    ENNReal.ofReal_toReal he.eSeminorm_lt_top.ne]
  have hnorm : eLpNorm (cubeEuclideanWspKernel s FiniteLpExponent.two f) 2
      (Gagliardo.gagliardoCubeMeasure Q) =
      eLpNorm (cubeEuclideanWspKernel s FiniteLpExponent.two g) 2 (η.prod (volume.restrict Qp)) := by
    rw [← radial_translate_gagliardo_kernel z s, eLpNorm_comp_measurePreserving
      hgs.aestronglyMeasurable (radial_translate_gagliardo_measure z j)]
  rw [hnorm] at hn
  have hw : cubeBesovScaleWeight (-(3 / 8 : ℝ)) Q = (3 : ℝ) ^ (3 / 8 * (j : ℝ)) := by
    change ((3 : ℝ) ^ j) ^ (-(-(3 / 8 : ℝ))) = _
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [hw, ENNReal.ofReal_mul (besovGagliardoConstant_nonneg d)]
  have hn' : Gagliardo.cubeGagliardoESeminorm Q (3 / 8) 2 f ≤
      ENNReal.ofReal K * eLpNorm (cubeEuclideanWspKernel s FiniteLpExponent.two g) 2
        (η.prod (volume.restrict Qp)) := hn
  exact (mul_le_mul_right hn' _).trans_eq (by dsimp only [K, s]; ac_rfl)

end SpontaneousStochasticity.Reinsert
