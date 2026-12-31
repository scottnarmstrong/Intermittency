module

public import AnomalousScaling.Prelim.Defs.Error
import Algsuperdiff.Section3.Provider.ErrorComparison.HalfScaleExponentBridge
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper

/-!
# Ellipticity bounds for *The intermittent field*

The homogenization error bounds the three ellipticity factors in *The intermittent field*
`sections/05-dissipation.tex:26`.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.ErrorComparison

namespace AnomalousScaling.Exports

/-- ABK26 (2.58), (2.63) (*The intermittent field* (e.osc.ellipticity), 05:26). -/
theorem ellipticity_le_homogErrorS {d : ℕ} [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    σ⁻¹ * upperEllipticity (2 * t) (.finite 1) R x l a ≤
        1 + Real.sqrt 2 * homogErrorS t R x l a σ + 2 * homogErrorS t R x l a σ ^ 2 ∧
      σ * (lowerEllipticity (2 * t) (.finite 1) R x l a)⁻¹ ≤
        1 + Real.sqrt 2 * homogErrorS t R x l a σ + 2 * homogErrorS t R x l a σ ^ 2 ∧
      σ * (lowerEllipticity t (.finite 2) R x l a)⁻¹ ≤
        1 + Real.sqrt 2 * homogErrorS t R x l a σ + 2 * homogErrorS t R x l a σ ^ 2 := by
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  simp only [upperEllipticity_eq hF, lowerEllipticity_eq hF, homogErrorS, homogError_eq hF]
  let Q := originCube d l
  have h := max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul Q F ht hσ
  rw [add_right_comm] at h
  have htwo : 0 < 2 * t := mul_pos two_pos ht
  have hhalf : 2 * t / 2 = t := by ring
  have hUpper := LambdaSq_finite_one_le_half_two Q F htwo
  have hLower := lambdaSq_finite_one_inv_le_half_two Q F htwo
  rw [hhalf] at hUpper hLower
  exact ⟨(mul_le_mul_of_nonneg_left hUpper (inv_nonneg.mpr hσ.le)).trans
      ((le_max_left _ _).trans h),
    (mul_le_mul_of_nonneg_left hLower hσ.le).trans ((le_max_right _ _).trans h),
    (le_max_right _ _).trans h⟩

end AnomalousScaling.Exports
