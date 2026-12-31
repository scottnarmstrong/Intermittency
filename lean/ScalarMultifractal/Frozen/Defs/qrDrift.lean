module

public import AnomalousScaling.Frozen.Defs.IsShellModel

/-! # `qrDrift`

Source: *The multifractal structure*, `sections/09-thin.tex:26-38`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- `ℓ ∈ ℝ^d`, `ℓ_i = (k/2)(d − 2i + 1)` for `i = 1, …, d`, `k = d/((d − 1)(d + 2))`
(`09-thin.tex:12`); the index `i : Fin d` is `i + 1` of the source. -/
@[expose] def qrDrift (d : ℕ) (_hd : 2 ≤ d) (i : Fin d) : ℝ :=
  (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) / 2 * ((d : ℝ) - 2 * ((i : ℝ) + 1) + 1)

end

end ScalarMultifractal
