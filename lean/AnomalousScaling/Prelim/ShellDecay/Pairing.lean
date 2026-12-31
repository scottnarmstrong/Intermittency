module

public import Homogenization.Sobolev.Foundations.AxisCube
public import Homogenization.Sobolev.Foundations.CoerciveH1
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import AnomalousScaling.Prelim.ShellDecay.Transport
import AnomalousScaling.Prelim.ShellDet.Adjoint
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalComparisonBridges
import Homogenization.Ambient.BlockMatrix

/-!
# Duality between separated forcing and observation regions
-/

public section

open Homogenization MeasureTheory Set Filter
open scoped ENNReal

namespace AnomalousScaling.Prelim.ShellDecay

/-- Pairing the solution gradient with a weight supported near the observation
point costs an additional factor `t^(-d/2)` when the forcing stays near a
distant cell. The same estimate applies to weights for either derivative order. -/
theorem exists_shellWeight_pairing_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b a : Vec d) (S : ℝ), 0 < S →
        ∀ (u : H10Function (axisCube b S)) (G : Vec d → Vec d) (χ : ℝ),
          0 ≤ χ →
          (∀ᵐ y ∂volume.restrict (axisCube b S),
            ‖HilbertVec.ofVec (G y)‖ ≤ (axisCube a 3).indicator (fun _ => χ) y) →
          (∀ φ : H10Function (axisCube b S),
            ∫ y in axisCube b S, vecDot (u.grad y) (φ.grad y) =
              -(∫ y in axisCube b S, vecDot (G y) (φ.grad y))) →
          ∀ (x y : Vec d), y ∈ axisCube b S →
            ∀ t : ℝ, 0 < t → 4 * (d : ℝ) * t ≤ S / 2 →
              axisCube b S ∩ axisCube a 3 ⊆ euclideanBall y t →
              Disjoint (euclideanBall x (2 * t)) (euclideanBall y (4 * (d : ℝ) * t)) →
              ∀ η : Vec d → Vec d,
                MemLp (fun p => HilbertVec.ofVec (η p)) 2 volume →
                (∀ p ∉ axisCube b S ∩ euclideanBall x (2 * t), η p = 0) →
                |∫ p in axisCube b S, vecDot (η p) (u.grad p)| ≤
                  C * χ * t ^ (-(d : ℝ) / 2) *
                    (eLpNorm (fun p => HilbertVec.ofVec (η p)) 2 volume).toReal := by
  obtain ⟨C, hC, hadj⟩ := exists_dirichletDivergence_harmonicBound d
  refine ⟨(3 : ℝ) ^ d * C, by positivity, ?_⟩
  intro b a S hS u G χ hχ hG heq x y hy t ht htS hcell hsep η hη hsupp
  let W := axisCube b S
  let A := axisCube a 3
  let B := euclideanBall y (4 * (d : ℝ) * t)
  let V := W ∩ B
  have hW := isOpenBoundedConvexDomain_axisCube b S
  have hA := isOpen_axisCube a 3
  have hV : IsOpen V := hW.isOpen.inter (isOpen_euclideanBall _ _)
  have hηV : ∀ᵐ p ∂volume.restrict V, η p = 0 := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with p hp
    exact hsupp p fun h => (Set.disjoint_left.1 hsep h.2 hp.2)
  have hηW : MemVectorL2 W η :=
    CubeCalderonZygmund.memVectorL2_of_memLp_hilbertifyVecField hη
  obtain ⟨v, -, hv, hdual⟩ :=
    AnomalousScaling.Prelim.ShellDet.exists_dirichletShellAdjoint d hW ⟨y, hy⟩ hV inter_subset_left hηW hηV
  have hve (φ : H10Function W) :
      (∫ p in W, vecDot (v.grad p) (φ.grad p)) =
        -(∫ p in W, vecDot (-η p) (φ.grad p)) := by
    have hh := hdual φ (fun p => -φ.grad p) fun ψ => by
      simp only [vecDot_neg_left, integral_neg, neg_neg]
    simpa only [vecDot_neg_left, integral_neg, neg_neg, vecDot_comm (φ.grad _) (v.grad _)] using hh.symm
  have hvbd := hadj b S hS v hηW.neg hve y hy t ht htS (hηV.mono fun p h => by change -η p = 0; rw [h, neg_zero])
  have hvA := ae_restrict_of_ae_restrict_of_subset
    (show W ∩ A ⊆ W ∩ euclideanBall y t from fun p hp => ⟨hp.1, hcell hp⟩) hvbd
  have hηnorm : ‖toHilbertVectorL2OfVecField hηW‖ ≤
      (eLpNorm (fun p => HilbertVec.ofVec (η p)) 2 volume).toReal := by
    rw [CubeCalderonZygmund.norm_toHilbertVectorL2OfVecField_eq_eLpNorm_toReal]
    exact ENNReal.toReal_mono hη.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hzero : (∫ p in W, vecDot (G p) (v.grad p)) =
      ∫ p in W ∩ A, vecDot (G p) (v.grad p) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hW.isOpen.measurableSet.nullMeasurableSet
      inter_subset_left ?_
    filter_upwards [ae_imp_of_ae_restrict hG] with p hp hp'
    have hpa : p ∉ A := fun ha => hp'.2 ⟨hp'.1, ha⟩
    have he := hp hp'.1
    rw [Set.indicator_of_notMem hpa] at he
    have hz : G p = 0 := (HilbertVec.continuousLinearEquivVec d).symm.injective
      (norm_le_zero_iff.1 he)
    rw [hz, vecDot_zero_left]
  let M := (eLpNorm (fun p => HilbertVec.ofVec (η p)) 2 volume).toReal
  let L := C * t ^ (-(d : ℝ) / 2) * M
  have hG' := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : W ∩ A ⊆ W) hG
  have hbound : ∀ᵐ p ∂volume.restrict (W ∩ A), ‖vecDot (G p) (v.grad p)‖ ≤ χ * L := by
    filter_upwards [hvA, hG', ae_restrict_mem (hW.isOpen.inter hA).measurableSet] with p hp hgp hpa
    rw [Set.indicator_of_mem hpa.2] at hgp
    have hL : ‖HilbertVec.ofVec (v.grad p)‖ ≤ L :=
      hp.trans (mul_le_mul_of_nonneg_left (hv.trans hηnorm) (by positivity))
    calc
      _ = |inner ℝ (HilbertVec.ofVec (G p)) (HilbertVec.ofVec (v.grad p))| := by
        rw [Real.norm_eq_abs, HilbertVec.inner_def]
      _ ≤ _ := (abs_real_inner_le_norm _ _).trans (mul_le_mul hgp hL (norm_nonneg _) hχ)
  have hvol : volume A = ENNReal.ofReal ((3 : ℝ) ^ d) := by
    dsimp only [A]
    rw [axisCube, Real.volume_pi_Ioo]
    simp
  have hfinite : volume (W ∩ A) ≤ volume A := measure_mono inter_subset_right
  have hAtop : volume A ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  let _ : IsFiniteMeasure (volume.restrict (W ∩ A)) :=
    isFiniteMeasure_restrict.2 ((lt_of_le_of_lt hfinite (lt_top_iff_ne_top.mpr hAtop)).ne)
  have hmeasure : (volume.restrict (W ∩ A)).real univ ≤ (3 : ℝ) ^ d := by
    rw [Measure.real, Measure.restrict_apply_univ]
    simpa only [hvol, ENNReal.toReal_ofReal (by positivity : 0 ≤ (3 : ℝ) ^ d)] using
      ENNReal.toReal_mono hAtop hfinite
  rw [hdual u G heq, abs_neg, hzero, ← Real.norm_eq_abs]
  calc
    _ ≤ χ * L * (volume.restrict (W ∩ A)).real univ := norm_integral_le_of_norm_le_const hbound
    _ ≤ χ * L * (3 : ℝ) ^ d := mul_le_mul_of_nonneg_left hmeasure (by
      have : 0 ≤ M := ENNReal.toReal_nonneg
      dsimp only [L]; positivity)
    _ = _ := by dsimp only [L, M]; ring

end AnomalousScaling.Prelim.ShellDecay
