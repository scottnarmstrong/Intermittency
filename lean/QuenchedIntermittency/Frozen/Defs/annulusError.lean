module

public import AnomalousScaling.Frozen.Defs.latticePt
public import QuenchedIntermittency.Frozen.Defs.boundedCellError

/-! # `annulusError`

Source: *Quenched intermittency*, `sections/10-bounded.tex:72-76`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `W_ι(z) = ∑_{n<ι} β^{ι−n} max {ℰ(z + y + □_n) : y ∈ 3^n ℤ^d ∩ (□_ι ∖ □_{ι−1})}` ((e.b.W),
`10-bounded.tex:72–76`), `β = 3^{−s/2} = 3^{−1/64}`. The term `j` is the scale `n = ι − 1 − j`; the
sum and the maxima are taken in `ℝ≥0∞` (the series may diverge; a maximum over the empty set is
`0`). -/
@[expose] def annulusError (M : ABKModel d) (ι : ℤ) (z : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 64 : ℝ) * ((j : ℝ) + 1))) *
    ⨆ (y : Fin d → ℤ) (_ : latticePt (ι - 1 - j) y ∈ cube 0 ι \ cube 0 (ι - 1)),
      ENNReal.ofReal (boundedCellError M (z + latticePt (ι - 1 - j) y) (ι - 1 - j) ω)

end

end QuenchedIntermittency
