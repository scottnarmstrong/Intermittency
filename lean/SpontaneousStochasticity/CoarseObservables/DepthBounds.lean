module

public import SpontaneousStochasticity.CoarseObservables.UniformAggregates
public import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # Bounds for the discarded descendants of a cube -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization (Mat TriadicCube CoeffField openCubeSet IsEllipticFieldOn)
open Homogenization.Book.Ch02

variable {d : ℕ} [NeZero d]

/-- At every depth the two ellipticity maxima are bounded in terms of just
the dimension and the two microscopic ellipticity constants of the parent. -/
theorem cutoff_ellipticity_depth_bounds (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (n : ℕ) :
    (0 ≤ maxDescendantBMatrixNormAtScale Q (Q.scale - (n : ℤ)) a ∧
      maxDescendantBMatrixNormAtScale Q (Q.scale - (n : ℤ)) a ≤
        4 * (d : ℝ) * (a.coeffOn Q).lam⁻¹ * (a.coeffOn Q).Lam ^ 2) ∧
    (0 ≤ maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (n : ℤ)) a ∧
      maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (n : ℤ)) a ≤
        4 * (d : ℝ) * (a.coeffOn Q).lam⁻¹) := by
  let A := Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField (cubeDomain Q) (a.coeffOn Q)
  have he : IsEllipticFieldOn (a.coeffOn Q).lam (a.coeffOn Q).Lam (openCubeSet Q) A :=
    Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_isEllipticFieldOn
      (cubeDomain Q) (a.coeffOn Q)
  have hd := pointwiseCoeffField_openCube_descendant_data Q (a.coeffOn Q)
  have hn : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (by exact_mod_cast Nat.zero_le n)
  refine ⟨⟨maxDescendantBMatrixNormAtScale_nonneg Q hn a, ?_⟩,
    ⟨maxDescendantSigmaStarInvMatrixNormAtScale_nonneg Q hn a, ?_⟩⟩
  · have hb :=
      Homogenization.maxDescendantBBlockNormAtScale_le_uniform_of_isEllipticFieldOn_openCubeSet_of_openCubeDescendantDeterministicCoarseData
        (Q := Q) (a := A) he hd n
    simpa only [Fintype.card_fin] using
      (maxDescendantBMatrixNormAtScale_le_maxDescendantBBlockNormAtScale (a := a) Q hn).trans hb
  · have hb :=
      Homogenization.maxDescendantSigmaStarInvNormAtScale_le_uniform_of_isEllipticFieldOn_openCubeSet_of_openCubeDescendantDeterministicCoarseData
        (Q := Q) (a := A) he hd n
    simpa only [Fintype.card_fin] using
      (maxDescendantSigmaStarInvMatrixNormAtScale_le_maxDescendantSigmaStarInvNormAtScale (a := a) Q hn).trans hb

/-- Uniform geometric truncation error for the squared defect in the paper. -/
theorem cutoff_defect_sq_depth_tail (Q : TriadicCube d) (a : TriadicCoeffFamily d)
    (a₀ : Mat d) {s : ℝ} (hs : 0 < s) (N : ℕ) :
    (∑' n : ℕ, geometricWeight s 2 (n + N) *
        maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - ((n + N : ℕ) : ℤ)) a a₀) ≤
      Real.rpow 3 (-s * 2 * (N : ℝ)) * normalizedBlockResponseUniformBound Q a a₀ := by
  refine coarse_geometric_sum_tail_le (q := 2) (mul_pos hs (by norm_num))
    (fun n => maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (n : ℤ)) a a₀) ?_ ?_ N
  · intro n
    exact maxDescendantNormalizedBlockResponseAtScale_nonneg Q
      (sub_le_self _ (by exact_mod_cast Nat.zero_le n)) a a₀
  · intro n
    exact maxDescendantNormalizedBlockResponseAtScale_le_uniform Q
      (sub_le_self _ (by exact_mod_cast Nat.zero_le n)) a a₀

end SpontaneousStochasticity.CoarseObservables
