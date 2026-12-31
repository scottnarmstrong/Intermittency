module

public import SpontaneousStochasticity.Energygood.OverlapOrder
public import Homogenization.Sobolev.Fractional.EuclideanGagliardoCoordinateBridgeP

/-! # Exact overlap control of the Euclidean fractional seminorm -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory
open scoped ENNReal

/-- Measurable vector data yield a strongly measurable fractional difference kernel. -/
theorem block_euclideanWspKernel_aestronglyMeasurable {d : ℕ}
    (Q : TriadicCube d) (s : FractionalOrder) (p : FiniteLpExponent)
    {F : Vec d → Vec d} (hF : Measurable F) :
    AEStronglyMeasurable (cubeEuclideanWspKernel s p F) (Gagliardo.gagliardoCubeMeasure Q) := by
  let : MeasurableSpace (HilbertVec d) := borel _
  let : BorelSpace (HilbertVec d) := ⟨rfl⟩
  have hc : Continuous (fun z : Vec d × Vec d => HilbertVec.ofVec (z.1 - z.2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_fst.sub continuous_snd)
  have hd : Continuous (fun z : Vec d × Vec d => euclideanDist z.1 z.2) := by
    simpa only [euclideanDist, euclideanNorm_eq_norm_ofVec, Function.comp_def] using hc.norm
  have hr := hd.measurable.pow_const (-(s.1 + (d : ℝ) / p.exponent.toReal))
  have hdiff := (hF.comp measurable_fst).sub (hF.comp measurable_snd)
  have hnorm : Measurable (fun z : Vec d × Vec d => HilbertVec.ofVec (F z.1 - F z.2)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp hdiff
  exact (hr.smul hnorm).aestronglyMeasurable

/-- Coordinatewise application of ABK (C.3) bounds the vector Gagliardo
seminorm in the block carrier by a common 3/4 overlap depth supremum.
The scalar comparison and the finite-dimensional kernel comparison use
the same normalized cube measures. -/
theorem exists_block_fractional_le_of_overlap_depth_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (Q : TriadicCube d) (F : Vec d → Vec d) (M : ℝ≥0∞),
      Measurable F →
      (∀ i : Fin d, MemLp (fun x => F x i) 2 (normalizedCubeMeasure Q)) →
      ∀ hF : ∀ i : Fin d, ExactOverlapIntegrable Q (fun x => F x i),
      (∀ (i : Fin d) (j : ℕ), exactOverlapDepthTerm Q (3 / 4) 2
        (fun x => F x i) (hF i) j ≤ M) →
      cubeEuclideanWspESeminorm Q ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two F ≤
        C * (3 : ℝ≥0∞) ^ ((Q.scale : ℝ) * (3 / 8)) * M := by
  let s : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
  let p := FiniteLpExponent.two
  let K := ((1 - (3 : ℝ≥0∞) ^ (-(3 / 4 : ℝ)))⁻¹) ^ ((2 : ℝ)⁻¹)
  let A := Gagliardo.gagliardoBesovLowerConstant d
  let B := cubeCoordinateGagliardoComparisonConstant d p
  let C := (B * (d : ℝ≥0∞)) ^ ((2 : ℝ)⁻¹) * A * K
  have hB := cubeCoordinateGagliardoComparisonConstant_lt_top d p
  have hA : A < ∞ := by
    unfold A Gagliardo.gagliardoBesovLowerConstant
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)
  refine ⟨C, ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ hA)
    block_exactOverlap_order_change_constant_lt_top, ?_⟩
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top hB.ne (ENNReal.natCast_ne_top d))
  intro Q F M hm hmem hi hdepth
  let L := (3 : ℝ≥0∞) ^ ((Q.scale : ℝ) * (3 / 8))
  let T := A * (K * L * M)
  have hcoord (i : Fin d) :
      (Gagliardo.cubeGagliardoESeminorm Q s.1 2 (fun x => F x i)) ^ (2 : ℝ) ≤ T ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, ENNReal.rpow_two]
    have H := gagliardo_sq_le_exactOverlapScalarSeminormTwo s Q (fun x => F x i)
      (hi i) ((measurable_pi_apply i).comp hm) (hmem i)
    rw [ENNReal.rpow_two] at H
    have H' := block_exactOverlap_scalar_order_change Q (fun x => F x i) (hi i)
    have hTop := iSup_le (hdepth i)
    exact H.trans (by
      rw [← mul_pow]
      exact pow_le_pow_left' (mul_le_mul_right (H'.trans (mul_le_mul_right hTop _)) A) 2)
  have hE : cubeCoordinateGagliardoPowerEnergy Q s p F ≤ (d : ℝ≥0∞) * T ^ (2 : ℝ) := by
    change (∑ i : Fin d, (Gagliardo.cubeGagliardoESeminorm Q s.1 2 (fun x => F x i)) ^ (2 : ℝ)) ≤ _
    exact (Finset.sum_le_sum fun i _ => hcoord i).trans (by simp)
  have H := (cubeEuclideanWspESeminorm_rpow_le_ambientHilbert Q s p F
    (block_euclideanWspKernel_aestronglyMeasurable Q s p hm)).trans
      ((cubeAmbientHilbertWspESeminorm_rpow_le_coordinateGagliardoPowerEnergy Q s p F hm).trans
        (mul_le_mul_right hE B))
  change (cubeEuclideanWspESeminorm Q s p F) ^ (2 : ℝ) ≤ B * ((d : ℝ≥0∞) * T ^ (2 : ℝ)) at H
  have H' := ENNReal.rpow_le_rpow H (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
  rw [ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0), ← mul_assoc B,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0)] at H'
  calc
    _ ≤ _ := H'
    _ = C * L * M := by dsimp only [T, C]; ring

end SpontaneousStochasticity.Energygood
