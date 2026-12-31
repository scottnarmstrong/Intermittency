module

import IntermittentField.Provider.exists_boundedContinuous_generator
public import IntermittentField.Frozen.Defs.generator

/-! # `exists_boundedContinuous_generator`

Source: *The intermittent field*, `sections/01-statements.tex:494-497`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `𝓛f` is bounded and continuous for `f ∈ C²_c` (so `⟨𝓛f⟩_s` of Theorem 4.4(1) is `designAverage` of a
bounded continuous function). Non-vacuity of the `Lf` binder of `designAverage_one_block`. -/
theorem exists_boundedContinuous_generator {r : ℕ} (f : (Fin r → Mat d) → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∃ g : (Fin r → Mat d) →ᵇ ℝ, ⇑g = generator f :=
  by exact IntermittentField.Provider.exists_boundedContinuous_generator f hf hfc

end

end IntermittentField
