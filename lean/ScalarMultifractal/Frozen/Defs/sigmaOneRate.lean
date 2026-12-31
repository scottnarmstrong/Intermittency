module

public import AnomalousScaling.Frozen.Defs.cube
public import ScalarMultifractal.Frozen.Defs.qrDrift

/-! # `sigmaOneRate`

Source: *The multifractal structure*, `sections/09-thin.tex:26-38`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `J(x) = min {|z − ℓ|²/(2k) : z ∈ ℝ^d, ∑_i z_i = 0, 2 max_i z_i − 1 = x}` for `x ≥ −1`
(`09-thin.tex:15`), `k = d/((d − 1)(d + 2))`, Euclidean norm. Written as the infimum, which is the
minimum: the constraint set is a nonempty closed set and the function is coercive
(`09-thin.tex:42`). -/
@[expose] def sigmaOneRate [NeZero d] (_hd : 2 ≤ d) (x : ℝ) (_hx : -1 ≤ x) : ℝ :=
  ⨅ z : {z : Fin d → ℝ // ∑ i, z i = 0 ∧ 2 * Finset.univ.sup' Finset.univ_nonempty z - 1 = x},
    (∑ i, (z.1 i - qrDrift d _hd i) ^ 2) / (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2))))

end

end ScalarMultifractal
