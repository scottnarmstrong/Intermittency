module

public import AZCondensed.Frozen.Defs.IsNormalizedPair
import Homogenization.Sobolev.H1.Algebra.H10Function

/-! # Scaling a solution pair by its positive normalization bound -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ} {U : Set (Vec d)}

private theorem child_holder_smul_le {t : ℝ} (ht : 0 < t) (f : Vec d → Vec d) :
    holderHalfSeminorm U (t • f) ≤ ENNReal.ofReal t * holderHalfSeminorm U f := by
  conv_rhs => rw [holderHalfSeminorm]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun v hv ↦ (iInf₂_le (t • v) (hv.fun_comp (t • ·))).trans_eq ?_
  simp only [ENNReal.mul_iSup, Pi.smul_apply, ← smul_sub]
  congr 1 with x
  congr 1 with hx
  congr 1 with y
  congr 1 with hy
  congr 1 with hxy
  rw [← ENNReal.ofReal_mul ht.le, ← mul_div_assoc]
  simp only [vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht.le]

private theorem child_oscillation_smul (j : ℤ) {t : ℝ} (ht : 0 ≤ t) (f : Vec d → ℝ) :
    oscillationScaled j U (t • f) = t * oscillationScaled j U f := by
  have hav : volumeAverage U (t • f) = t * volumeAverage U f := by
    simp only [volumeAverage, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring
  have hsq : volumeAverage U (fun x ↦ (t * f x - t * volumeAverage U f) ^ 2) =
      t ^ 2 * volumeAverage U (fun x ↦ (f x - volumeAverage U f) ^ 2) := by
    simp only [← mul_sub, mul_pow, volumeAverage, integral_const_mul]
    ring
  simp only [oscillationScaled, normalizedL2On, hav, Pi.smul_apply, smul_eq_mul, hsq]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

/-- A positive upper bound for the budget can be used to normalize the
solution and forcing by a single scaling. -/
theorem child_normalizedPair_inv_smul (M : ABKModel d) (i : ℤ) (a : CoeffField d)
    (u : H1Function U) (g : VectorL2 U) (hu : IsDivFormWeakSolutionOn a U u g)
    {K : ℝ} (hK : 0 < K) (hsize : normalizedSize M i U u g ≤ ENNReal.ofReal K) :
    IsNormalizedPair M i U a (K⁻¹ • u) (K⁻¹ • g) := by
  let t := K⁻¹
  have ht : 0 < t := inv_pos.2 hK
  have hf : (↑(t • g) : Vec d → Vec d) =ᵐ[volume.restrict U] t • (↑g : Vec d → Vec d) :=
    Lp.coeFn_smul t g
  constructor
  · intro φ
    have hL : (fun x ↦ vecDot (matVecMul (a x) ((t • u).grad x)) (φ.toH1Function.grad x)) =
        fun x ↦ t * vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) := by
      funext x
      rw [H1Function.smul_grad]
      change vecDot (matVecMul (a x) (t • u.grad x)) _ = _
      rw [matVecMul_smul, vecDot_smul_left]
    have hR : (fun x ↦ vecDot ((t • g) x) (φ.toH1Function.grad x)) =ᵐ[volume.restrict U]
        fun x ↦ t * vecDot (g x) (φ.toH1Function.grad x) := by
      filter_upwards [hf] with x hx
      rw [hx, Pi.smul_apply, vecDot_smul_left]
    change (∫ x in U, _) = -(∫ x in U, vecDot ((t • g : VectorL2 U) x) (φ.toH1Function.grad x))
    rw [hL, integral_const_mul, integral_congr_ae hR, integral_const_mul, hu φ, mul_neg]
  · have hs : sizeDelta M i U (↑(t • g : VectorL2 U) : Vec d → Vec d) ≤
        ENNReal.ofReal t * sizeDelta M i U g := by
      unfold sizeDelta
      rw [mul_left_comm (ENNReal.ofReal t)]
      apply mul_le_mul' le_rfl
      have hh : holderHalfSeminorm U (↑(t • g) : Vec d → Vec d) = holderHalfSeminorm U (t • (↑g : Vec d → Vec d)) := by
        unfold holderHalfSeminorm
        simp only [show ∀ v, (v =ᵐ[volume.restrict U] (↑(t • g) : Vec d → Vec d)) ↔
          (v =ᵐ[volume.restrict U] t • (↑g : Vec d → Vec d)) from fun _ ↦
            ⟨(·.trans hf), (·.trans hf.symm)⟩]
      rw [hh]
      exact child_holder_smul_le ht _
    change normalizedSize M i U (t • u) (t • g) ≤ 1
    unfold normalizedSize at hsize ⊢
    rw [H1Function.smul_toFun]
    change ENNReal.ofReal (oscillationScaled i U (t • u.toFun)) + _ ≤ 1
    rw [child_oscillation_smul i ht.le, ENNReal.ofReal_mul ht.le]
    refine (add_le_add le_rfl hs).trans ?_
    rw [← mul_add]
    refine (mul_le_mul' le_rfl hsize).trans_eq ?_
    rw [← ENNReal.ofReal_mul ht.le, show t * K = 1 from inv_mul_cancel₀ hK.ne', ENNReal.ofReal_one]

end AZCondensed.Maximal
