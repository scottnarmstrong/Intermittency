module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # `radialDisplacement`

Source: *The intermittent field*, `sections/01-statements.tex:468-475`. -/

public section

open Filter Topology
open scoped ENNReal NNReal Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The displacement `r v` for a radius `0 < r ≤ 3⁻⁴` and a unit direction `v`, as a point of the closed Euclidean ball of
radius `3⁻⁴` (the displacements of (3.40)–(3.41) and of Quenched Theorem 3.13). -/
@[expose] def radialDisplacement {d : ℕ} (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((3 : ℝ) ^ (-4 : ℤ)) :=
  ⟨r • (v : EuclideanSpace ℝ (Fin d)), by
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos hr.1]
    exact hr.2⟩

end

end IntermittentField
