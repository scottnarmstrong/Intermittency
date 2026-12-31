module

public import Homogenization.Sobolev.Fractional.EuclideanGagliardoCoordinateBridgeP
public import Homogenization.Sobolev.WeakDerivatives
import Homogenization.Ambient.CoefficientFieldHilbert

/-! # The fractional product kernel for the centered scalar load -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization
open scoped ENNReal

/-- The order used for the omitted-block divergence load. -/
noncomputable abbrev blockLoadOrder : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩

private theorem energygood_norm_basisVec {d : ℕ} (i : Fin d) :
    ‖HilbertVec.ofVec (basisVec i)‖ = 1 := by
  have H := HilbertVec.norm_sq_eq_vecDot (HilbertVec.ofVec (basisVec i))
  change ‖HilbertVec.ofVec (basisVec i)‖ ^ 2 = vecNormSq (basisVec i) at H
  rw [vecNormSq_basisVec] at H
  nlinarith only [H, norm_nonneg (HilbertVec.ofVec (basisVec i))]

/-- The forcing-kernel square splits into the scalar difference kernel
and a radial error kernel, with the original scalar value in its first slot. -/
theorem block_load_product_kernel_sq {d : ℕ} (i : Fin d) (v : Vec d → ℝ)
    (B : Vec d → Vec d) (x y : Vec d) {L H : ℝ}
    (hB : ‖HilbertVec.ofVec (B y)‖ ≤ L)
    (hDiff : ‖HilbertVec.ofVec (B x - B y)‖ ≤ H * euclideanDist x y) :
    ‖cubeEuclideanWspKernel blockLoadOrder FiniteLpExponent.two
        (fun z => v z • B z) (x, y)‖ ^ 2 ≤
      2 * L ^ 2 * ‖cubeEuclideanWspKernel blockLoadOrder FiniteLpExponent.two
        (fun z => v z • basisVec i) (x, y)‖ ^ 2 +
      2 * H ^ 2 * (v x) ^ 2 * euclideanDist x y ^ (-((d : ℝ) - 5 / 4)) := by
  by_cases hxy : x = y
  · subst y
    have hz : cubeEuclideanWspKernel blockLoadOrder FiniteLpExponent.two
        (fun z => v z • B z) (x, x) = 0 := by
      rw [cubeEuclideanWspKernel_apply]
      change _ • (HilbertVec.ofVecL d) (v x • B x - v x • B x) = 0
      rw [sub_self, map_zero, smul_zero]
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact add_nonneg (by positivity)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))
  let r := euclideanDist x y
  let a : ℝ := -(3 / 8 + (d : ℝ) / 2)
  have hr : 0 < r := lt_of_le_of_ne (euclideanDist_nonneg _ _) (Ne.symm (fun h => hxy (euclideanDist_eq_zero_iff.mp h)))
  have hv : v x • B x - v y • B y = v x • (B x - B y) + (v x - v y) • B y := by
    simp only [smul_sub, sub_smul]
    abel
  have hnorm :
      ‖HilbertVec.ofVec (v x • B x - v y • B y)‖ ≤
        |v x| * (H * r) + |v x - v y| * L := by
    rw [hv]
    change ‖(HilbertVec.ofVecL d) (v x • (B x - B y) + (v x - v y) • B y)‖ ≤ _
    simp only [map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left hDiff (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
  have hks : ‖cubeEuclideanWspKernel blockLoadOrder FiniteLpExponent.two
      (fun z => v z • basisVec i) (x, y)‖ = r ^ a * |v x - v y| := by
    rw [cubeEuclideanWspKernel_apply, norm_smul, FiniteLpExponent.two_exponent,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    change ‖r ^ a‖ * ‖HilbertVec.ofVec (v x • basisVec i - v y • basisVec i)‖ = _
    rw [← sub_smul]
    change ‖r ^ a‖ * ‖(HilbertVec.ofVecL d) ((v x - v y) • basisVec i)‖ = _
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.le _),
      Real.norm_eq_abs, show ‖(HilbertVec.ofVecL d) (basisVec i)‖ = 1 from energygood_norm_basisVec i,
      mul_one]
  rw [cubeEuclideanWspKernel_apply, norm_smul, hks, FiniteLpExponent.two_exponent,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  change (‖r ^ a‖ * ‖HilbertVec.ofVec (v x • B x - v y • B y)‖) ^ 2 ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  have hs := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hr.le a) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hr.le a)) 2
  have hx := sq_nonneg (L * (r ^ a * |v x - v y|) - H * |v x| * (r ^ a * r))
  have he : (r ^ a * r) ^ 2 = r ^ (-((d : ℝ) - 5 / 4)) := by
    rw [show r ^ a * r = r ^ (a + 1) by
      conv_lhs => rhs; rw [← Real.rpow_one r]
      exact (Real.rpow_add hr _ _).symm]
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    dsimp [a]
    norm_num
    ring
  refine hs.trans ?_
  calc
    _ ≤ 2 * (L * (r ^ a * |v x - v y|)) ^ 2 +
        2 * (H * |v x| * (r ^ a * r)) ^ 2 := by nlinarith only [hx]
    _ = _ := by
      rw [mul_pow (H * |v x|), mul_pow H, sq_abs, he]
      ring

end SpontaneousStochasticity.Energygood
