module

public import AnomalousScaling.Prelim.Defs.Weighted
public import Homogenization.CoarseGraining.Definitions
import AnomalousScaling.Prelim.Perturb.Centering
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms

/-!
# Scale budgets for the centered perturbation
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz (matrixNorm_le_sq_mul_norm)
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_center_matrixNorm_le {U G : Set (Vec d)} (hconv : Convex ℝ U)
    (hG : MeasurableSet G) (hvol : 0 < (volume G).toReal) (hGU : G ⊆ U)
    {K : Vec d → Mat d} (hK : IsSkewW2Infty U K) {D L : ℝ}
    (hD : ∀ y ∈ U, matrixDerivativeNorm (fderiv ℝ K y) ≤ D)
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ L) :
    matTranspose (volumeAverageMat G K) = -volumeAverageMat G K ∧
      ∀ x ∈ U, matrixNorm (K x - volumeAverageMat G K) ≤ (d : ℝ) ^ 3 * D * L := by
  obtain ⟨hs, h⟩ := perturb_centering hconv hG hvol hGU hK hD hdiam
  refine ⟨hs, fun x hx ↦ (matrixNorm_le_sq_mul_norm _).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)).trans_eq (by ring)

/-- The two derivative budgets at a smaller scale, with the appropriate
factor for each order. -/
theorem perturb_scaled_derivatives {D T S : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T) {l k : ℤ}
    (h : (3 : ℝ) ^ l * D + ((3 : ℝ) ^ l) ^ 2 * T ≤ S) :
    let r := (3 : ℝ) ^ (k - l)
    max (((3 : ℝ) ^ k) ^ 2 * T) ((3 : ℝ) ^ k * D) ≤ max (r ^ 2) r * S := by
  intro r
  have hr : 0 ≤ r := zpow_nonneg three_pos.le _
  have hD' : (3 : ℝ) ^ l * D ≤ S :=
    (le_add_of_nonneg_right (by positivity)).trans h
  have hT' : ((3 : ℝ) ^ l) ^ 2 * T ≤ S :=
    (le_add_of_nonneg_left (by positivity)).trans h
  have hS : 0 ≤ S := (by positivity : 0 ≤ (3 : ℝ) ^ l * D).trans hD'
  have he : (3 : ℝ) ^ k = r * (3 : ℝ) ^ l := by
    dsimp [r]
    rw [← zpow_add₀ three_pos.ne', sub_add_cancel]
  rw [he, mul_pow, mul_assoc, mul_assoc]
  exact max_le (mul_le_mul (le_max_left _ _) hT' (by positivity) (le_max_left _ _ |>.trans' (sq_nonneg _)))
    (mul_le_mul (le_max_right _ _) hD' (by positivity) (hr.trans (le_max_right _ _)))

end AnomalousScaling
