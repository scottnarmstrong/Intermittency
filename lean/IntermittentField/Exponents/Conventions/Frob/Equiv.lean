module

public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.rotCube
public import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Frozen.eq_cellMatrix_iff
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.FirstOrder.Mean.Symmetry
import AnomalousScaling.Prelim.Pullback.Cells

/-!
# Cell matrices under signed permutations (AZ Lemma 5.1(b), 08:27-28)

For a signed permutation matrix `R` there is a lattice automorphism `T` with `𝔹_{Ty}(ω) = R 𝔹_y(ω^{R,0}) Rᵗ`
for the cell matrices of `□_l` (`cellMatrix`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.FirstOrder
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ}

/-- The cell matrices of `□_l` in the environment `ω^{R,0}`, `R` a signed permutation matrix, are
`Rᵗ 𝔹_{Ty}(ω) R`, where `T` permutes the cell indices. -/
theorem exconv_cellMatrix_signedPerm [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l)
    {R : Mat d} (hR : IsSignedPermutationMatrix R) :
    ∃ T : (Fin d → ℤ) ≃+ (Fin d → ℤ), (∀ y, T y ∈ cellIndex d n (l - 2) ↔ y ∈ cellIndex d n (l - 2)) ∧
      ∀ (y : Fin d → ℤ) (hy : y - 0 ∈ cellIndex d n (l - 2)) (hy' : T y - 0 ∈ cellIndex d n (l - 2))
        (ω : ℤ → ShellField d),
        cellMatrix hν hl hy' ω = R * cellMatrix hν hl hy (envPull R 0 ω) * R.transpose := by
  have hRo : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    exact hR.mul_transpose_self
  obtain ⟨T, hT, hpres, -⟩ := mean_signedPermutation_geometry hR
  refine ⟨T, fun y ↦ ?_, fun y hy hy' ω ↦ ?_⟩
  · change latticePt n (T y) ∈ openCubeSet (originCube d (l - 2)) ↔
      latticePt n y ∈ openCubeSet (originCube d (l - 2))
    rw [hT]
    simpa only [cube, zero_vadd, vadd_eq_add, zero_add] using hpres (l - 2) (latticePt n y)
  have hC := rotCube_isDomain hRo 0 l
  have hz : (3 : ℝ) ^ n • (fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by
    funext i
    simp
  refine ((eq_cellMatrix_iff hν hl hy' ω _).2 fun ξ ↦ ?_).symm
  have h := volumeAverageVec_rotCube_cell hν hl hy hRo ω ξ hC
    (coeffField_isUniformlyElliptic hν l ω hC.2.1)
  have hset : rotCube R ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n = cube ((3 : ℝ) ^ n • fun i ↦ ((T y) i : ℝ)) n := by
    have := mean_rotCube_eq_cube hRo hpres (latticePt n y) n
    rwa [← hT] at this
  have key : ∀ U : Set (Vec d), U = cube ((3 : ℝ) ^ n • fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) l →
      ∀ (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
        (ha : IsUniformlyElliptic U (coeffField ν l ω)),
      volumeAverageVec (cube ((3 : ℝ) ^ n • fun i ↦ ((T y) i : ℝ)) n)
        (solutionGrad U hU (coeffField ν l ω) ha ξ 0) =
      cubeAverage hν l ((3 : ℝ) ^ n • fun i ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) ω
        (cube ((3 : ℝ) ^ n • fun i ↦ ((T y) i : ℝ)) n) ξ := by
    rintro U rfl hU ha
    rfl
  rw [← key (rotCube R 0 l) (by rw [mean_rotCube_eq_cube hRo hpres, hz]; exact congrArg (cube · l) (Matrix.mulVec_zero R))
    hC (coeffField_isUniformlyElliptic hν l ω hC.2.1), ← hset, h]
  rw [Matrix.mul_assoc]
  exact (Matrix.mulVec_mulVec ξ R _).symm.trans (congrArg R.mulVec (Matrix.mulVec_mulVec ξ _ _).symm)

end IntermittentField
