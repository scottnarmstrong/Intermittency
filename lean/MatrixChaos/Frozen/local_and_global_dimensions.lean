module

import MatrixChaos.Provider.local_and_global_dimensions
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # `local_and_global_dimensions`

Source: *Matrix multiplicative chaos*, Lemma 12.1, `sections/12-spectra.tex:3-9`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Lemma 12.1 (`12-spectra.tex:3-7`), local and global dimensions of a nonzero finite Borel measure. -/
theorem local_and_global_dimensions {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    ((∀ᵐ x ∂μ, (α : EReal) ≤ lowerLocalDim μ x) →
      ∀ G : Set X, MeasurableSet G → 0 < μ G → (α : EReal) ≤ hausdorffDim G) ∧
    ((∀ᵐ x ∂μ, upperLocalDim μ x ≤ α) →
      ∃ G : Set X, MeasurableSet G ∧ μ Gᶜ = 0 ∧ packingDim G ≤ α) :=
  by exact MatrixChaos.Provider.local_and_global_dimensions hμ hα

end MatrixChaos
