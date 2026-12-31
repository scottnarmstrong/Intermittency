module

public import IntermittentField.Zero.Dissipation.Variation
public import IntermittentField.Zero.Dissipation.PairBox
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.Model.Core.Facts

/-! # The density of `μ_e` on a cube (09:10)

For a matrix measure `𝓜` with positive semidefinite values, `μ_e(Q)/|Q| = e·(|Q|⁻¹ 𝓜(Q)) e` for the
cube `Q = c + □_k` (`zdiss_density_eq`): the density of `μ_e` on a child of a cell is `zdissX0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

instance zdissMu_isFiniteMeasure (μ : VectorMeasure (Vec d) (Mat d)) (e : Vec d) :
    IsFiniteMeasure (zdissMu μ e) := by
  unfold zdissMu
  infer_instance

theorem zdiss_vecDot_smul (c : ℝ) (A : Mat d) (e : Vec d) :
    vecDot e (matVecMul (c • A) e) = c * vecDot e (matVecMul A e) := by
  simp only [vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem zdiss_density_eq (μ : VectorMeasure (Vec d) (Mat d)) (e : Vec d)
    (hpsd : ∀ E, MeasurableSet E → (μ E).PosSemidef) (c : Vec d) (k : ℤ) :
    (zdissMu μ e (cube c k)).toReal / ((3 : ℝ) ^ k) ^ d =
      vecDot e (matVecMul (((volume (cube c k)).toReal)⁻¹ • μ (cube c k)) e) := by
  have hnn : 0 ≤ vecDot e (matVecMul (μ (cube c k)) e) := by
    have := (hpsd _ (AnomalousScaling.measurableSet_cube c k)).dotProduct_mulVec_nonneg e
    simpa [vecDot, matVecMul, dotProduct, Matrix.mulVec] using this
  rw [zdiss_totalVariation_apply μ e hpsd (AnomalousScaling.measurableSet_cube c k),
    ENNReal.toReal_ofReal hnn, zdiss_vecDot_smul, TwoLevel.chain_volume_cube, div_eq_inv_mul]

end IntermittentField
