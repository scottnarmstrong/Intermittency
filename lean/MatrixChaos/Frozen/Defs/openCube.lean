module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # `openCube`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:467` and `sections/12-spectra.tex:25, 128`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The bounded open cube `a + (0, r)^d` (`01-statements.tex:467`). -/
def openCube (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (_hr : 0 < r) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Metric.ball (fun i : Fin d => a i + r / 2) (r / 2)

end MatrixChaos
