module

public import Homogenization.Book.Ch02.HomogenizationError
public import Homogenization.Ambient.ScalarMatrix
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper

/-!
# Ellipticity controlled by the multiscale error

The ABK26 coarse ellipticity estimate at exponent two.

Adapted from `AnomalousScaling/Prelim/Shared/Ellipticity.lean` (the same-exponent case).
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.ErrorComparison

namespace AZCondensed.Prelim

/-- Equation (3.7). The two scalar-normalized coarse ellipticity constants are bounded by a
dimensional constant times the square of one plus the homogenization error. Coordinates on a
translated cube are centered at its center in the ABK family. -/
theorem coarseEllipticity_le_homogenizationError (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (F : TriadicCoeffFamily d),
      ∀ t σ : ℝ, 0 < t → 0 < σ →
        max (σ⁻¹ * LambdaSq Q t (.finite 2) F)
          (σ * (lambdaSq Q t (.finite 2) F)⁻¹) ≤
          C * (1 + HomogenizationErrorOnCube Q t .infinity (.finite 2) F
            (scalarMatrix (d := d) σ)) ^ 2 := by
  refine ⟨2, by norm_num, fun Q F t σ ht hσ ↦ ?_⟩
  apply (max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul Q F ht hσ).trans
  have he := homogenizationErrorOnCube_infinity_two_nonneg Q F (scalarMatrix (d := d) σ) ht
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    norm_num
  have h := mul_le_mul_of_nonneg_right hs he
  nlinarith only [h, he]

end AZCondensed.Prelim
