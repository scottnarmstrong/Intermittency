module

import IntermittentField.Provider.SamplingTree_prob_cell_le
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import IntermittentField.Frozen.Defs.SamplingTree_buffer
public import IntermittentField.Frozen.Defs.SamplingTree_prescribedCount

/-! # `SamplingTree.prob_cell_le`

Source: *The intermittent field*, `sections/01-statements.tex:281`. -/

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

/-- The claim in Definition 3.5 (`01-statements.tex:281`, last sentence), as a lemma: given the cell
of the root, the law of `Q_v` gives to each cell a probability at most `3^{d a K₁}` times the
uniform one, `3^{−d(s(root) − s(v))}`. -/
theorem prob_cell_le (S : SamplingTree d V) (π : PMF (Fin V → Fin d → ℤ))
    (hπ : S.IsSamplingLaw π) (v : Fin V) (q₀ c : Fin d → ℤ) :
    π.toOuterMeasure {q | q S.root = q₀ ∧ q v = c} ≤
      (3 : ℝ≥0∞) ^ (d * S.prescribedCount v * S.buffer) *
        (3 : ℝ≥0∞)⁻¹ ^ (d * (S.scale S.root - S.scale v).toNat) *
          π.toOuterMeasure {q | q S.root = q₀} :=
  by exact IntermittentField.Provider.SamplingTree.prob_cell_le S π hπ v q₀ c

end SamplingTree

end

end IntermittentField
