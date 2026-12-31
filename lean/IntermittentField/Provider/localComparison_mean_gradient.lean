module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Exports.Ellipticity
import AnomalousScaling.Exports.MeanGradient
import AnomalousScaling.Prelim.Compare.OffGrid
import IntermittentField.Local.Base.Comparison

/-! Proof of the theorem `IntermittentField.localComparison_mean_gradient`. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- Lemma 8.1(4): the mean gradient. -/
theorem localComparison_mean_gradient (d : ℕ) (hd : 2 ≤ d) (x : Vec d) (k : ℤ)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube x k) a) (ν : ℝ) (hν : 0 < ν)
    (hsym : ∀ᵐ p ∂volume.restrict (cube x k), symmPart (a p) = ν • (1 : Mat d))
    (σ : ℝ) (hσ : 0 < σ) (w : H1Function (cube x k))
    (hw : IsDivFormWeakSolutionOn a (cube x k) w 0) (t : ℝ) (ht : 0 < t) :
    haveI : NeZero d := ⟨by omega⟩
    Book.Ch02.vecNorm (volumeAverageVec (cube x k) w.grad) ^ 2 ≤
      (1 + Real.sqrt 2 * homogErrorS t 1 x k a σ + 2 * homogErrorS t 1 x k a σ ^ 2) *
        ((Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage (cube x k)
          fun p ↦ vecNormSq (w.grad p)))) ^ 2 :=
by
  let : NeZero d := ⟨by omega⟩
  have hmean := @Exports.vecNormSq_volumeAverageVec_grad_le d _ x k a
  rw [compare_rotCube_one] at hmean
  have hell := @Exports.ellipticity_le_homogErrorS d _ 1 (one_mem _) x k a
  rw [compare_rotCube_one] at hell
  let A := volumeAverage (cube x k) fun p ↦ vecNormSq (w.grad p)
  have hA : 0 ≤ A :=
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun p ↦ vecNormSq_nonneg (w.grad p))
  have henergy : (volumeAverage (cube x k)
      fun p ↦ vecDot (w.grad p) (matVecMul (a p) (w.grad p))) = ν * A := by
    dsimp only [A, volumeAverage]
    rw [integral_congr_ae (localBase_energy_eq hsym w.grad), integral_const_mul, mul_left_comm]
  have hX : ((Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt A)) ^ 2 = σ⁻¹ * (ν * A) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hσ.le, mul_pow, Real.sq_sqrt hν.le, Real.sq_sqrt hA]
  have h := hmean ha w hw ht
  rw [henergy] at h
  rw [Book.Ch02.vecNorm_sq_eq_vecNormSq, hX]
  calc
    _ ≤ (lowerEllipticity t (.finite 2) 1 x k a)⁻¹ * (ν * A) := h
    _ = (σ * (lowerEllipticity t (.finite 2) 1 x k a)⁻¹) * (σ⁻¹ * (ν * A)) := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hσ.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hell ha hσ ht).2.2
      (mul_nonneg (inv_nonneg.mpr hσ.le) (mul_nonneg hν.le hA))

end

end IntermittentField.Provider
