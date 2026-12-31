module

public import SpontaneousStochasticity.Frozen.Defs.ShellSequence

/-! # `matEntries`

Source: *Quenched intermittency*, `sections/01-statements.tex:169-174`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The entries `A ↦ (A_{ik})_{i,k}` of a matrix, as a continuous linear map
`Mat d →L[ℝ] (Fin d → Fin d → ℝ)` (`Matrix.of.symm`; `Mat d` carries Mathlib's entrywise
topology). It moves AZ's `Mat d`-valued shell fields into the plain arrays of `𝓑`. -/
@[expose] def matEntries (d : ℕ) : Mat d →L[ℝ] (Fin d → Fin d → ℝ) where
  toFun A := fun i k ↦ A i k
  map_add' A B := by funext i k; simp [Matrix.add_apply]
  map_smul' c A := by funext i k; simp [Matrix.smul_apply]
  cont := continuous_pi fun i ↦ continuous_pi fun k ↦ continuous_id.matrix_elem i k

end

end QuenchedIntermittency
