module

public import AnomalousScaling.Model.Core.Facts
public import ScalarMultifractal.Frozen.Defs.cubeCells

/-! Proof of `ScalarMultifractal.cubeCells_nonempty` (`sections/01-setting.tex:24-28`). -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

variable {d : ℕ}

/-- The cell family `𝒞_n(V)` is nonempty: it contains the cell of index `0`, the centre cell of `V`
(this is a condition in the definition of `partitionExponent` in *Matrix multiplicative chaos*). -/
theorem cubeCells_nonempty (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) : (cubeCells z k n h).Nonempty := by
  refine ⟨_, Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 (?_ : (0 : Fin d → ℤ) ∈ _))⟩
  refine mem_openCubeSet_originCube_iff.2 fun i ↦ ?_
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero, mul_zero]
  constructor <;> linarith only [h3]

end

end ScalarMultifractal.Provider
