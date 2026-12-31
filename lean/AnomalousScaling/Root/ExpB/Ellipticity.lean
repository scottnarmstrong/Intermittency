module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper

/-!
# Inverse ellipticity near a root

The constant-skew identity and the error bound in (e.root.lambda), AZ §7, line 317.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.ErrorComparison

namespace AnomalousScaling.Root

/-- Subtracting a constant skew matrix preserves the inverse ellipticity. At (s=1/8)
its normalized value is bounded by the squared homogenization error with the same shift. -/
theorem e_root_lambda {d : ℕ} [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {H : Mat d}
    (hH : matTranspose H = -H) {σ : ℝ} (hσ : 0 < σ) :
    σ * (lowerEllipticity (1 / 8) (.finite 2) R x l a)⁻¹ =
        σ * (lowerEllipticity (1 / 8) (.finite 2) R x l (fun y ↦ a y - H))⁻¹ ∧
    σ * (lowerEllipticity (1 / 8) (.finite 2) R x l (fun y ↦ a y - H))⁻¹ ≤
        2 * (1 + homogErrorS (1 / 8) R x l (fun y ↦ a y - H) σ) ^ 2 := by
  constructor
  · have hneg : matTranspose (-H) = -(-H) := by
      change (-H).transpose = -(-H)
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg hH
    rw [show (fun y ↦ a y - H) = fun y ↦ a y + (-H) by simp only [sub_eq_add_neg],
      lowerEllipticity_add_constant_skew hR ha hneg]
  · unfold lowerEllipticity homogErrorS homogError
    let Q := originCube d l
    let F := cubeFamily l (rigidPull R x (fun y ↦ a y - H))
    have ht : (0 : ℝ) < 1 / 8 := by norm_num
    have hmain := (le_max_right _ _).trans
      (max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul Q F ht hσ)
    let e := HomogenizationErrorOnCube Q (1 / 8) .infinity (.finite 2) F
      (scalarMatrix (d := d) σ)
    change σ * (lambdaSq Q (1 / 8) (.finite 2) F)⁻¹ ≤ 2 * (1 + e) ^ 2
    have he : 0 ≤ e := homogenizationErrorOnCube_infinity_two_nonneg Q F _ ht
    have hs : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      norm_num
    change _ ≤ 1 + 2 * e ^ 2 + Real.sqrt 2 * e at hmain
    linarith only [hmain, mul_le_mul_of_nonneg_right hs he, he]

end AnomalousScaling.Root
