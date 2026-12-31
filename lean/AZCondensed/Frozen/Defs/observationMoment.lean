module

public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.latticeAverage

/-! # `observationMoment` (Section 6)

Literal observation moment (6.3). `z` indexes the centre on the `3^(m-2)` lattice; stationarity
permits use of `z = 0`. The arithmetic average is the relative index sum divided by its cardinality.
The expectation is nonnegative extended integration. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `𝒮_p(m)` for the chosen observation, at lattice centre `3^(m-2) z`, used for `m ≥ n + 2`. -/
def observationMoment (M : ABKModel d) (n : ℤ) (e' : Vec d)
    (obs : Observation d n)
    (p : ℝ) (m : ℤ) (z : Fin d → ℤ) : ℝ≥0∞ :=
  let x : Vec d := (3 : ℝ) ^ (m - 2) • fun i ↦ (z i : ℝ)
  ∫⁻ ω, ENNReal.ofReal (latticeAverage x n (m - 2) fun y ↦
    Book.Ch02.vecNorm (observationVector M n e' obs x m y ω) ^ p) ∂M.P.toMeasure

end

end AZCondensed
