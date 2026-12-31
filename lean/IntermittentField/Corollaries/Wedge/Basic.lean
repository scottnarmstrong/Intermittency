module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import MatrixChaos.Frozen.Defs.wedgeNorm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import MatrixChaos.Lengths.Gen.VolumeBounds
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # Wedge norms of the columns `A e_a`: continuity and polynomial growth

For an orthonormal frame `e`, `A ↦ |Ae_1 ∧ ⋯ ∧ Ae_k|` is continuous on `Mat d` and bounded by `(d ‖A‖)^k`
for the entrywise sup norm (Corollary 3.8(b), `06:133`). -/

public section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace IntermittentField.Corollaries.Wedge

variable {d k : ℕ}

/-- The wedge norm of the images of a frame is continuous in the matrix. -/
theorem continuous_wedgeNorm_mulVec (e : Fin k → Fin d → ℝ) :
    Continuous fun A : Matrix (Fin d) (Fin d) ℝ => MatrixChaos.wedgeNorm fun a ↦ A *ᵥ e a := by
  refine Real.continuous_sqrt.comp (Continuous.matrix_det ?_)
  change Continuous (fun M : Matrix (Fin d) (Fin d) ℝ =>
      Matrix.of fun a b => ∑ i, (∑ j, M i j * e a j) * (∑ j, M i j * e b j))
  fun_prop

/-- For an orthonormal frame, the wedge norm of the images is at most `(d ‖A‖)^k`. -/
theorem wedgeNorm_mulVec_le (A : Matrix (Fin d) (Fin d) ℝ) {e : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) :
    MatrixChaos.wedgeNorm (fun a ↦ A *ᵥ e a) ≤ (d * ‖A‖) ^ k := by
  refine (MatrixChaos.Lengths.wedgeNorm_mulVec_bounds A e he).1.trans ?_
  refine pow_le_pow_left₀ (MatrixChaos.frobNorm_nonneg A) ?_ k
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [MatrixChaos.frobNorm_sq_eq_sum_entries, mul_pow]
  calc ∑ i, ∑ j, A i j ^ 2 ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖A‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Matrix.norm_entry_le_entrywise_sup_norm A) 2
    _ = (d : ℝ) ^ 2 * ‖A‖ ^ 2 := by simp [Finset.sum_const, pow_two]; ring

end IntermittentField.Corollaries.Wedge
