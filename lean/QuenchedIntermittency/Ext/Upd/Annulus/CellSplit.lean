module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.HomogDet.Identities
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Subdivision to an intermediate cutoff

The coarse-depth contribution in `sections/10-bounded.tex:42–45` can be bounded by a single
descendant average.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support AnomalousScaling

namespace QuenchedIntermittency

/-- In the \((2,2)\) response series, replace every shallower average by the
average at depth \(L\). The coarse weights have total mass at most one. -/
theorem homogenizationError_sq_split {d : ℕ} [NeZero d] (Q : TriadicCube d)
    {s : ℝ} (hs : 0 < s) (F : TriadicCoeffFamily d) (a₀ : Mat d) (L : ℕ) :
    let A j := descendantsAverage Q j (fun P ↦ normalizedBlockResponseMax P F a₀)
    (Book.Ch02.HomogenizationErrorOnCube Q s (.finite 2) (.finite 2) F a₀) ^ 2 ≤
      A L + ∑' j : ℕ, Homogenization.geometricWeight s 2 (j + L) * A (j + L) := by
  intro A
  classical
  have hsq := homogenizationErrorOnCube_two_two_sq_eq_tsum Q hs F a₀
  have hscale (j : ℕ) : descendantsAtScale Q (Q.scale - (j : ℤ)) = descendantsAtDepth Q j := by
    rw [descendantsAtScale_eq_descendantsAtDepth Q (by lia : Q.scale - (j : ℤ) ≤ Q.scale)]
    congr 1
    lia
  have hf (j : ℕ) : Book.Ch02.finsetAverageReal (descendantsAtScale Q (Q.scale - (j : ℤ)))
      (fun P ↦ normalizedBlockResponseMax P F a₀) = A j := by
    rw [hscale j]
    rfl
  rw [hsq]
  simp_rw [hf, Book.Ch02.geometricWeight_eq_old]
  have hw (j : ℕ) : 0 ≤ Homogenization.geometricWeight s 2 j :=
    Homogenization.geometricWeight_nonneg j (by positivity)
  have ha (j : ℕ) : 0 ≤ A j :=
    descendantsAverage_nonneg _ _ _ (fun P _ ↦ normalizedBlockResponseMax_nonneg P F a₀)
  have hsum : Summable fun j : ℕ ↦ Homogenization.geometricWeight s 2 j * A j := by
    apply Homogenization.summable_geometricWeight_mul_of_nonneg_of_le
      (C := Book.Ch02.normalizedBlockResponseUniformBound Q F a₀) (by positivity) ha
    intro j
    let D := Book.Ch02.normalizedBlockResponseUniformBound Q F a₀
    refine (descendantsAverage_le_descendantsAverage Q j (G := fun _ ↦ D) (fun P hP ↦
      normalizedBlockResponseMax_le_uniform_of_mem_descendantsAtScale F a₀ ((hscale j).symm ▸ hP))).trans_eq ?_
    have hcard : ((descendantsAtDepth Q j).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (descendantsAtDepth_nonempty Q j))
    simp only [descendantsAverage, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul, D]
  rw [← hsum.sum_add_tsum_nat_add L]
  apply add_le_add_left
  have hmono (j : ℕ) (hj : j ≤ L) : A j ≤ A L := by
    let J := fun P ↦ normalizedBlockResponseMax P F a₀
    have hsplit : descendantsAverage Q (j + (L - j)) J = A L := by
      rw [Nat.add_sub_of_le hj]
    rw [← hsplit, descendantsAverage_add_eq_descendantsAverage_descendantsAverage]
    exact descendantsAverage_le_descendantsAverage Q j
      (fun P _ ↦ normalizedBlockResponseMax_le_descendantsAverage F P (L - j) a₀)
  calc
    _ ≤ ∑ j ∈ Finset.range L, Homogenization.geometricWeight s 2 j * A L :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hmono j (Finset.mem_range.1 hj).le) (hw j)
    _ = (∑ j ∈ Finset.range L, Homogenization.geometricWeight s 2 j) * A L := by rw [Finset.sum_mul]
    _ ≤ A L := by
      have hwtotal : ∑ j ∈ Finset.range L, Homogenization.geometricWeight s 2 j ≤ 1 := by
        rw [← Homogenization.tsum_geometricWeight_eq_one (s := s) (q := 2) (by positivity)]
        exact Summable.sum_le_tsum _ (fun j _ ↦ hw j) (Homogenization.summable_geometricWeight (by positivity))
      exact mul_le_of_le_one_left (ha L) hwtotal

end QuenchedIntermittency
