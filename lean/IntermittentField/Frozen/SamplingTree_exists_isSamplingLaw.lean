module

import IntermittentField.Provider.SamplingTree_exists_isSamplingLaw
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw

/-! # `SamplingTree.exists_isSamplingLaw`

Source: *The intermittent field*, `sections/01-statements.tex:280-282`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

namespace SamplingTree

variable {V : ℕ}

/-- Non-vacuity of Definition 3.5: the sampled cells have a law. -/
theorem exists_isSamplingLaw (S : SamplingTree d V) : ∃ π, S.IsSamplingLaw π :=
  by exact IntermittentField.Provider.SamplingTree.exists_isSamplingLaw S

end SamplingTree

end

end IntermittentField
