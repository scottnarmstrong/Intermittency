module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.pairIndex

/-! # `farSigma` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- `𝒢_i = 𝓕_{≤L'}({x : dist(x, W'_i) ≥ 2√d 3^{L'}})`. -/
@[instance_reducible]
def farSigma (M : ABKModel d) (i : pairIndex d n L' L m) : MeasurableSpace (ℤ → ShellField d) :=
  sigmaLE M L' {x | ∀ y ∈ cube (latticePt n i.1.2) L',
    2 * Real.sqrt d * (3 : ℝ) ^ L' ≤ Book.Ch02.vecNorm (x - y)}

end

end AnomalousScaling
