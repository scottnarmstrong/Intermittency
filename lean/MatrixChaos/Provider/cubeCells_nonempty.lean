module

public import MatrixChaos.Frozen.Defs.cubeCells

/-! Proof of `MatrixChaos.cubeCells_nonempty`: the family of cells is not empty. -/

public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem cubeCells_nonempty (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (N : ℕ) :
    (cubeCells a r hr N).Nonempty := by
  let k : Fin d → Fin (3 ^ N) := fun _ => ⟨0, by positivity⟩
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩

end MatrixChaos.Provider
