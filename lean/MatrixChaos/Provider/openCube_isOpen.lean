module

public import MatrixChaos.Frozen.Defs.openCube

/-! Proof of `MatrixChaos.openCube_isOpen`: the open cube is an open set. -/

public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem openCube_isOpen (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    IsOpen (openCube a r hr) :=
  Metric.isOpen_ball.preimage (PiLp.continuous_ofLp 2 _)

end MatrixChaos.Provider
