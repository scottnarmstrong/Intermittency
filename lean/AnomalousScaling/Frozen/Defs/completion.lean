module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `completion` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The completion of a σ-algebra: it adds every subset of a null event. -/
@[instance_reducible]
def completion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : MeasurableSpace Ω) :
    MeasurableSpace Ω :=
  m ⊔ MeasurableSpace.generateFrom {s | μ s = 0}

end

end AnomalousScaling
