module

public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
import IntermittentField.Sampling.Law.Product
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Proof of `IntermittentField.SamplingTree.exists_isSamplingLaw`. -/


public section

namespace IntermittentField.Provider.SamplingTree

variable {d V : ℕ}

/-- Non-vacuity of Definition 3.5: the sampled cells have a law. -/
theorem exists_isSamplingLaw (S : SamplingTree d V) : ∃ π, S.IsSamplingLaw π := by
  refine ⟨⟨fun q ↦ ∏ w, S.kernel q w, ?_⟩, fun _ ↦ rfl⟩
  exact S.samplingKernel_product_tsum ▸ ENNReal.summable.hasSum

end IntermittentField.Provider.SamplingTree
