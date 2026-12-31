module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Restricting the localized representative to the top cube

The representative and bounds from Lemma `l.pre.regularity` (b) supply the two
scalar conditions in clause (c), sections/05-preliminaries.tex:327–329.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Metric

namespace AnomalousScaling.Prelim

variable {d : ℕ}

/-- The representative in clause (b) is continuous on the closed top cube,
where the average of the original function equals the representative's average. -/
theorem regularity_representative_on_topCube {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d) (l : ℤ)
    (u v : Vec d → ℝ) (M : ℝ)
    (hcont : ContinuousOn v (matVecMul R '' ball z (14 / 27 * (3 : ℝ) ^ l)))
    (hae : v =ᵐ[volume.restrict (matVecMul R '' ball z (14 / 27 * (3 : ℝ) ^ l))] u)
    (hholder : ∀ x ∈ matVecMul R '' ball z (14 / 27 * (3 : ℝ) ^ l),
      ∀ y ∈ matVecMul R '' ball z (14 / 27 * (3 : ℝ) ^ l),
        |v x - v y| ≤ M * (3 : ℝ) ^ ((l : ℝ) / 8) * vecNorm (x - y) ^ (7 / 8 : ℝ))
    (hbounded : ∀ x ∈ matVecMul R '' ball z (14 / 27 * (3 : ℝ) ^ l),
      |v x - volumeAverage (rotCube R z l) u| ≤ M * (3 : ℝ) ^ l) :
    let W := rotCube R z l
    ContinuousOn v (closure W) ∧ v =ᵐ[volume.restrict W] u ∧
      (∀ x ∈ W, ∀ y ∈ W, |v x - v y| ≤
        M * (3 : ℝ) ^ ((l : ℝ) / 8) * vecNorm (x - y) ^ (7 / 8 : ℝ)) ∧
      ∀ᵐ x ∂volume.restrict W, |v x - volumeAverage W v| ≤ M * (3 : ℝ) ^ (l : ℝ) := by
  let W := rotCube R z l
  let H := matVecMul R '' ball z (14 / 27 * (3 : ℝ) ^ l)
  let S := matTranspose R
  let r := (3 : ℝ) ^ l / 2
  have hr : r < 14 / 27 * (3 : ℝ) ^ l := by
    have hp : 0 < (3 : ℝ) ^ l := zpow_pos (by norm_num) _
    dsimp [r]
    linarith only [hp]
  have hclosed : IsClosed (matVecMul S ⁻¹' closedBall z r) :=
    isClosed_closedBall.preimage (Matrix.mulVecLin S).toContinuousLinearMap.continuous
  have hsub : closure W ⊆ H := by
    have hW : W ⊆ matVecMul S ⁻¹' closedBall z r := by
      rintro _ ⟨y, hy, rfl⟩
      change dist (matVecMul S (matVecMul R y)) z ≤ r
      rw [matVecMul_transpose_matVecMul hR, dist_eq_norm]
      exact (mem_cube_iff_norm_sub_lt.1 hy).le
    intro x hx
    refine ⟨matVecMul S x, (closedBall_subset_ball hr) (closure_minimal hW hclosed hx), ?_⟩
    exact matVecMul_matVecMul_transpose hR x
  have hWH : W ⊆ H := subset_closure.trans hsub
  have haeW := ae_restrict_of_ae_restrict_of_subset hWH hae
  have havg : volumeAverage W v = volumeAverage W u := by
    rw [volumeAverage, volumeAverage, integral_congr_ae haeW]
  refine ⟨hcont.mono hsub, haeW, fun x hx y hy ↦ hholder x (hWH hx) y (hWH hy), ?_⟩
  filter_upwards [ae_restrict_mem (rotCube_isDomain hR z l).1.measurableSet] with x hx
  rw [havg, Real.rpow_intCast]
  exact hbounded x (hWH hx)

end AnomalousScaling.Prelim
