module

public import AnomalousScaling.Fresh.Shell.Stationary

/-! # `axialStrain`

Source: *Quenched intermittency*, `sections/01-statements.tex:357-360`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The axial strain `𝖷 = c*^{−1/2} e₁·𝚿(0)e₁` of one shell field `𝐣₀` (e.order.strain,
`01-statements.tex:358`), for `c* > 0`, with `𝚿(0)` the one-shell matrix of AZ Lemma 6.1(c) at `x = 0`, AZ's
`oneShellStationary 0` (the limit of `𝚿_{0,B_ρ}(0)` along `ρ = 3ⁿ`; Euclidean balls, as in Step 1 of §11). -/
@[expose] def axialStrain [NeZero d] (cstar : ℝ) (_hcstar : 0 < cstar)
    (j : ShellField d) : ℝ :=
  cstar ^ (-(1 / 2 : ℝ)) * Fresh.oneShellStationary 0 j 0 0

end

end QuenchedIntermittency
