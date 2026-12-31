module

public import AZCondensed.Frozen.Defs.observationValue
public import AZCondensed.Frozen.Defs.threeScaleRemainderGrad
public import AZCondensed.Frozen.Defs.threeScaleRemainderFun
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue

/-! # `defectObservation` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The vector ρ_y^d, using the canonical interior representative. Used for `n + 2 ≤ c ≤ L ≤ m` on the nested cubes. -/
def defectObservation (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (m L c : ℤ) (z z' y : Vec d) (ω : ℤ → ShellField d) : Vec d :=
  fun i ↦ observationValue n e' obs y
    (shrinkingAverageLimit (threeScaleRemainderFun M m L c z z' ω (Pi.single i 1)))
    (threeScaleRemainderGrad M m L c z z' ω (Pi.single i 1))

end

end AZCondensed
