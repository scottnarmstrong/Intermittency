module

public import AnomalousScaling.Frozen.Defs.solutionGrad
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Model.Basic.AverageMatrix

/-! A tool shared by the proofs of `IntermittentField.eq_cubeMatrix_iff` and `IntermittentField.eq_rotCubeMatrix_iff`:
an auxiliary lemma, not a statement of the paper. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- A matrix is determined by its action on the basis: if for each `ξ` some vector field `F ξ`
is the image `B₀ ξ` of a fixed matrix, then `B ξ = F ξ` for all `ξ` iff `B` is the matrix of
columns `F e_k`. Proof device of the two characterizations below (not a definition). -/
theorem eq_matrix_of_columns_iff [NeZero d] (U : Set (Vec d))
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (a : CoeffField d)
    (ha : IsUniformlyElliptic U a) (S : Set (Vec d))
    (hS : IsOpen S ∧ Bornology.IsBounded S ∧ S.Nonempty) (hSU : S ⊆ U) (B : Mat d) :
    B = Matrix.of (fun i k ↦ volumeAverageVec S (solutionGrad U hU a ha (Pi.single k 1) 0) i) ↔
      ∀ ξ, matVecMul B ξ = volumeAverageVec S (solutionGrad U hU a ha ξ 0) := by
  obtain ⟨B₀, hB₀, huniq⟩ := Model.existsUnique_averageMatrix hU.2.1 ha
    (fun ξ ↦ solutionZeroTrace U hU a ha ξ 0)
    (fun ξ ↦ (eq_solution_iff U hU a ha ξ 0 _).1 rfl) hS.1.measurableSet hSU
    (hS.1.measure_pos volume hS.2.2) hS.2.1.measure_lt_top
  have hcol : Matrix.of (fun i k ↦ volumeAverageVec S (solutionGrad U hU a ha (Pi.single k 1) 0) i)
      = B₀ := by
    ext i k
    have h := congrFun (hB₀ (Pi.single k 1)) i
    simp only [matVecMul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h.symm
  rw [hcol]
  exact ⟨fun h ↦ h ▸ hB₀, fun h ↦ huniq B h⟩

end IntermittentField
