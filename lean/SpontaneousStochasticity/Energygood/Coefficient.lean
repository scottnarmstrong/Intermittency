module

public import SpontaneousStochasticity.Interfaces.Energygood

/-! # The matrix representative of the centered coefficient family -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization Homogenization.Book.Ch02 Interfaces

/-- The centered coefficient family has the expected pointwise matrix values. -/
theorem block_centeredCoeffFamily_origin_toCoeffField {d : ℕ}
    (ν : {v : ℝ // 0 < v}) (K : C(Vec d, Mat d)) (hK : ∀ x, (K x).transpose = -K x)
    (adjoint : Bool) (Q : TriadicCube d) (x : Vec d) :
    ((Blocksetup.blockCenteredCoeffFamily ν 0 K hK adjoint).coeffOn Q).toCoeffField x =
      ν.1 • (1 : Mat d) + Compare.comparisonOrient adjoint (K x) := by
  cases adjoint
  · change ν.1 • (1 : Mat d) + K (x + 0) = ν.1 • (1 : Mat d) + K x
    rw [add_zero]
  · change ν.1 • (1 : Mat d) + (K (x + 0)).transpose =
      ν.1 • (1 : Mat d) + (K x).transpose
    rw [add_zero]

/-- Orienting a viscosity coefficient can be computed by orienting just its skew part. -/
theorem block_orient_viscosity_add {d : ℕ} (a : Bool) (ν : ℝ) (K : Mat d) :
    Compare.comparisonOrient a (ν • (1 : Mat d) + K) =
      ν • (1 : Mat d) + Compare.comparisonOrient a K := by
  cases a
  · rfl
  · change (ν • (1 : Mat d) + K).transpose = ν • (1 : Mat d) + K.transpose
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]

end SpontaneousStochasticity.Energygood
