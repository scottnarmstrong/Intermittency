module

public import SpontaneousStochasticity.Cellpair.GradientTest
import SpontaneousStochasticity.Cellpair.HolderProjection
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Hölder tests of the gradient with arbitrary trace -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace
open scoped ENNReal

private theorem cellpair_vector_L2_of_essSup {d : ℕ} (Q : Homogenization.TriadicCube d)
    {F : Vec d → Vec d} (hF : MemVectorL2 (openCubeSet Q) F) {D : ℝ} (hD : 0 ≤ D)
    (h : eLpNorm (fun x => HilbertVec.ofVec (F x)) ⊤ (volumeMeasureOn (openCubeSet Q)) ≤
      ENNReal.ofReal D) :
    ‖toHilbertVectorL2OfVecField hF‖ ≤ D * Real.sqrt (cubeVolume Q) := by
  let μ := volumeMeasureOn (openCubeSet Q)
  let f (x : Vec d) := HilbertVec.ofVec (F x)
  have hf : MemLp f 2 μ := memHilbertVectorL2_hilbertifyVecField hF
  have hμ : μ Set.univ = ENNReal.ofReal (cubeVolume Q) := by
    change volume.restrict (openCubeSet Q) Set.univ = _
    rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal (volume_openCubeSet_lt_top Q).ne,
      volume_openCubeSet_toReal]
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ⊤)
    le_top hf.aestronglyMeasurable
  norm_num only [ENNReal.toReal_ofNat, ENNReal.toReal_top, div_zero, sub_zero] at hb
  rw [hμ] at hb
  have hc := hb.trans (mul_le_mul_left h _)
  have hor : ENNReal.ofReal D * ENNReal.ofReal (cubeVolume Q) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (D * Real.sqrt (cubeVolume Q)) := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_mul hD, ENNReal.ofReal_rpow_of_nonneg
      (cubeVolume_pos Q).le (by norm_num)]
  rw [hor] at hc
  change ‖hf.toLp f‖ ≤ _
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hD (Real.sqrt_nonneg _)))

/-- The Hölder estimate holds with the sum of a uniform bound and a Hölder
seminorm bound, both for the Euclidean vector norm. Bounds on the closed cube
give these hypotheses by restriction. -/
theorem exists_abs_integral_cellpair_gradient_holder_le {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) {a β : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hβ : a / 2 < β) (_ : β ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {gamma : ℝ}
      (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
      (ν : {v : ℝ // 0 < v}) (reverse : Bool) {K : ℝ} (_ : 1 ≤ K)
      (_ : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
        matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
          (anchoredCellCoeff hgamma k (cubeDomain R) ν reverse)) ≤
          K * cubeScaleFactor R ^ (-a))
      (v : H1Function (openCubeSet Q))
      (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d)))
      (G : Vec d → Vec d) (_ : ContinuousOn G (closure (openCubeSet Q)))
      (A H : ℝ), 0 ≤ A → 0 ≤ H →
      (∀ x ∈ openCubeSet Q, ‖HilbertVec.ofVec (G x)‖ ≤ A) →
      (∀ x ∈ openCubeSet Q, ∀ y ∈ openCubeSet Q,
        ‖HilbertVec.ofVec (G x - G y)‖ ≤ H * ‖HilbertVec.ofVec (x - y)‖ ^ β) →
      let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
      |∫ x in openCubeSet Q, vecDot (v.grad x) (G x)| ≤ B *
        (Real.sqrt K * Real.sqrt (∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
          (anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse) Z Z x) +
          K * Real.sqrt (∫ x in openCubeSet Q, (j.1.2 x) ^ 2)) * (A + H) := by
  obtain ⟨B, hB, htest⟩ := exists_abs_integral_cellpair_gradient_test_le Q ha ha' hβ
  let c := Real.sqrt (cubeVolume Q)
  let M := max 1 ((d : ℝ) ^ (β / 2))
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left ..)
  refine ⟨B * (M * c), by positivity [Real.sqrt_nonneg (cubeVolume Q)], ?_⟩
  intro gamma hgamma k ν reverse K hK hcost v j G hGcont A H hA hH hsup hosc
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    Domain.instIsFiniteMeasureVolumeMeasureOn (cubeDomain Q)
  have hcG : ContinuousOn (fun x => HilbertVec.ofVec (G x)) (openCubeSet Q) :=
    (HilbertVec.ofVecL d).continuous.comp_continuousOn (hGcont.mono subset_closure)
  have hL : MemHilbertVectorL2 (openCubeSet Q) (fun x => HilbertVec.ofVec (G x)) := by
    refine MemLp.of_bound (hcG.aestronglyMeasurable (measurableSet_openCubeSet Q)) A ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_openCubeSet Q)] with x hx
    exact hsup x hx
  have hG : MemVectorL2 (openCubeSet Q) G :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' hL
  let T := M * c * (A + H)
  have hT : 0 ≤ T := by positivity [Real.sqrt_nonneg (cubeVolume Q)]
  have hsupLp : eLpNorm (fun x => HilbertVec.ofVec (G x)) ⊤ (volumeMeasureOn (openCubeSet Q)) ≤
      ENNReal.ofReal A := by
    change eLpNorm (hilbertifyVecField G) ⊤ (volumeMeasureOn (openCubeSet Q)) ≤ _
    rw [eLpNorm_exponent_top (memHilbertVectorL2_hilbertifyVecField hG).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_openCubeSet Q)] with x hx
    exact hsup x hx
  have hnorm : ‖toHilbertVectorL2OfVecField hG‖ ≤ T := by
    refine (cellpair_vector_L2_of_essSup Q hG hA hsupLp).trans ?_
    dsimp only [T]
    calc
      _ ≤ (A + H) * c := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hH) (Real.sqrt_nonneg _)
      _ ≤ _ := by
        rw [mul_comm (A + H), mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hA hH)) (le_max_left ..)
  have hres (n : ℕ) :
      ‖toHilbertVectorL2OfVecField (hG.sub (memVectorL2_cellpair_projection Q n G))‖ ≤
        T * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ β := by
    let r := cubeScaleFactor Q / (3 : ℝ) ^ n
    have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
    have h := cellpair_projection_essSup_le_holder Q n hH (by linarith : 0 < β) hG hosc
    refine (cellpair_vector_L2_of_essSup Q
      (hG.sub (memVectorL2_cellpair_projection Q n G))
      (by positivity [hr.le]) h).trans ?_
    change ((d : ℝ) ^ (β / 2) * r ^ β * H) * c ≤ T * r ^ β
    have hm := mul_le_mul (le_max_right (1 : ℝ) ((d : ℝ) ^ (β / 2)))
      (le_add_of_nonneg_left hA : H ≤ A + H) hH hM
    have he := mul_le_mul_of_nonneg_right hm (mul_nonneg (Real.sqrt_nonneg (cubeVolume Q))
      (Real.rpow_nonneg hr.le β))
    dsimp only [T]
    convert he using 1 <;> ring
  exact (htest hgamma k ν reverse hK hcost v j G hG T hT hnorm hres).trans_eq
    (by dsimp only [T]; ring)

end SpontaneousStochasticity.Cellpair
