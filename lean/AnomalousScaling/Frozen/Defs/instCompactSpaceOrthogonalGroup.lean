module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary

/-! # `instCompactSpaceOrthogonalGroup` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `O(d)` is compact. -/
instance instCompactSpaceOrthogonalGroup : CompactSpace (Matrix.orthogonalGroup (Fin d) ℝ) := by
  refine isCompact_iff_compactSpace.mp
    ((IsCompact.matrix (m := Fin d) (n := Fin d) (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      ).of_isClosed_subset isClosed_unitary fun A hA i j ↦ ?_)
  have hsum : (∑ k : Fin d, A k j ^ 2) = 1 := by
    simpa [Matrix.mul_apply, pow_two] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (A := A)).mp hA) j) j
  have h := Finset.single_le_sum (fun k _ ↦ sq_nonneg (A k j)) (Finset.mem_univ i)
  rw [hsum] at h
  constructor <;> nlinarith [sq_nonneg (A i j - 1), sq_nonneg (A i j + 1)]

end

end AnomalousScaling
