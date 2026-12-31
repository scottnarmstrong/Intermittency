module

public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testSmul
public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.funPairing
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! Order and algebra of the dual Sobolev norm and the matrix test pairing. -/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Increasing the order of the test norm shrinks its unit ball. -/
theorem sobolevNegNorm_mono {s s' : ℝ} (h : s ≤ s')
    (L : (Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ) :
    sobolevNegNorm s' L ≤ sobolevNegNorm s L := by
  apply iSup₂_le
  intro Φ hΦ
  have hnorm : sobolevNormSq s Φ ≤ sobolevNormSq s' Φ :=
    lintegral_mono fun ξ =>
      mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (by positivity) : 1 ≤ 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) h)) le_rfl
  exact le_iSup_of_le Φ (le_iSup_of_le (hnorm.trans hΦ) le_rfl)

/-- The dual Sobolev norm is subadditive, also for functionals with infinite norm. -/
theorem sobolevNegNorm_add_le (s : ℝ)
    (L L' : (Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ) :
    sobolevNegNorm s (L + L') ≤ sobolevNegNorm s L + sobolevNegNorm s L' := by
  apply iSup₂_le
  intro Φ hΦ
  exact (enorm_add_le (L Φ) (L' Φ)).trans
    (add_le_add (le_iSup_of_le Φ (le_iSup_of_le hΦ le_rfl))
      (le_iSup_of_le Φ (le_iSup_of_le hΦ le_rfl)))

/-- A scalar cutoff can be placed on either argument of the matrix pairing. -/
theorem funPairing_testSmul
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    funPairing (testMatrix (testSmul χ Φ)) g = funPairing (testMatrix Φ) (fun x => χ x • g x) := by
  unfold funPairing
  congr 1
  funext x
  simp only [frob_eq_sum_entries, testMatrix, testSmul, Matrix.of_apply, TestFunction.bilinLeftCLM_apply,
    ContinuousLinearMap.mul_apply', Matrix.smul_apply, smul_eq_mul]
  simp only [mul_assoc, mul_left_comm]

end MatrixChaos
