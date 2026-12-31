module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `freshV` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `V(ζ) = ((d + 1)|ζ|² I − 2 ζ ⊗ ζ) / ((d − 1)(d + 2))`. -/
def freshV (ζ : Vec d) : Mat d := fun i j ↦
  (((d : ℝ) + 1) * vecNormSq ζ * (1 : Mat d) i j - 2 * (ζ i * ζ j)) /
    (((d : ℝ) - 1) * ((d : ℝ) + 2))

end

end AnomalousScaling
