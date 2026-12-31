module

public import MatrixChaos.Frozen.Defs.cubeCells
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Proof of `MatrixChaos.cubeCells_measurableSet`: the cells are Borel sets. -/

public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem cubeCells_measurableSet (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (N : ℕ) :
    ∀ Q ∈ cubeCells a r hr N, MeasurableSet Q := by
  intro Q hQ
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hQ
  exact (Metric.isClosed_closedBall.preimage (PiLp.continuous_ofLp 2 _)).measurableSet

end MatrixChaos.Provider
