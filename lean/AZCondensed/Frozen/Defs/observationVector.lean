module

public import AZCondensed.Frozen.Defs.observationValue
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue

/-! # `observationVector` (Section 3.6 and the proof of Lemma 3.5)

The two vectors of (3.26). The coefficient cutoff is `m`. Increments use ABK's
`shrinkingAverageLimit`, equal to the interior continuous representative by
`shrinkingAverageLimit_eq_of_local`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported (shrinkingAverageLimit)
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The coordinates of the chosen vector `η(z,m,y)` in (3.26), used for `m ≥ n + 2`. -/
def observationVector (M : ABKModel d) (n : ℤ) (e' : Vec d)
    (obs : Observation d n)
    (z : Vec d) (m : ℤ) (y : Vec d) (ω : ℤ → ShellField d) : Vec d :=
  fun i ↦ observationValue n e' obs y
    (shrinkingAverageLimit (harmonicCubeFun M z m ω (Pi.single i 1)))
    (harmonicCubeGrad M z m ω (Pi.single i 1))

end

end AZCondensed
