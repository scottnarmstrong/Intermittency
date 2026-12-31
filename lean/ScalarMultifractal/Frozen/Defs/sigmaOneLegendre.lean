module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.Frozen.Defs.sigmaOneRate

/-! # `sigmaOneLegendre`

Source: *The multifractal structure*, `sections/09-thin.tex:26-38`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `K_d(q) = sup_{x ≥ −1} (qx − J(x))` (`09-thin.tex:16`). The supremum is finite for every `q`, as
`J(x) = (d + 2)(x − x_*)²/8` for `x ≥ x_*` (Lemma 9.3(a)). -/
@[expose] def sigmaOneLegendre [NeZero d] (hd : 2 ≤ d) (q : ℝ) : ℝ :=
  ⨆ x : {x : ℝ // -1 ≤ x}, (q * x.1 - sigmaOneRate (d := d) hd x.1 x.2)

end

end ScalarMultifractal
