module

import IntermittentField.Generator.Basic.Continuous
public import IntermittentField.Frozen.Defs.generator

/-! Proof of `IntermittentField.exists_boundedContinuous_generator`: a `C²_c` function has a bounded
continuous generator (`generator_continuous`, `generator_hasCompactSupport`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem exists_boundedContinuous_generator {r : ℕ} (f : (Fin r → Mat d) → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∃ g : (Fin r → Mat d) →ᵇ ℝ, ⇑g = generator f := by
  have hc := generator_continuous hf
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (generator_hasCompactSupport hfc)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc C hC, rfl⟩

end

end IntermittentField.Provider
