module

public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.observationValue
public import AZCondensed.Frozen.Defs.latticeAverage
public import AZCondensed.Frozen.Defs.coeffField
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue

/-! # `maximalAverage` (Section 3.5 and Section 6)

Literal supremum (6.18) over normalized weak solution pairs. The forcing is represented by an L²
element and the scalar observation uses the canonical interior representative from ABK's
shrinking-average limit. The centre is indexed by `z` on the `3^(m-2)` lattice. Supremum and powers
are extended nonnegative. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported (shrinkingAverageLimit)
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `R_W` of (6.18), for `W = 3^(m-2) z + □_m`, used for `m ≥ n + 2`. -/
def maximalAverage (M : ABKModel d) (n : ℤ) (e' : Vec d)
    (obs : Observation d n)
    (p : ℝ) (m : ℤ) (z : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  let y : Vec d := (3 : ℝ) ^ (m - 2) • fun i ↦ (z i : ℝ)
  let W := cube y m
  ⨆ (u : H1Function W) (g : VectorL2 W)
    (_ : IsNormalizedPair M m W (coeffField M.nu m ω) u g),
    (ENNReal.ofReal (latticeAverage y n (m - 2) fun x ↦
      |observationValue n e' obs x (shrinkingAverageLimit u) u.grad| ^ p)) ^ (1 / p)

end

end AZCondensed
