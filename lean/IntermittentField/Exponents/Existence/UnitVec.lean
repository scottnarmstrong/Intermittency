module

public import AnomalousScaling.Exports.MatrixOperatorNormP3

/-!
# Unit vector for the inviscid exponents

The first coordinate vector provides a unit direction for evaluating structure functions.
-/

public section

open Homogenization

namespace IntermittentField

/-- In dimension at least two, there is a vector of Euclidean norm one. -/
theorem exexist_unit_vec (d : ℕ) (hd : 2 ≤ d) : ∃ e : Vec d, Book.Ch02.vecNorm e = 1 := by
  refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_⟩
  simp [Book.Ch02.vecNorm]

end IntermittentField
