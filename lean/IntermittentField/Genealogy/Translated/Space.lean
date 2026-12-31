module

public import IntermittentField.Limits.Convergence.MatSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Borel structure on `Fin k → Mat d × Mat d`

The carrier of the limit statement of `tendsto_cells_translated` (pairs `(𝔹_Q, 𝕐_Q)` of matrices for `k`
cells). As in `MatSpace`: once for the topology that the elementwise norm induces, once for the product
topology. -/

public section

open MeasureTheory Homogenization
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

/-- The measurable space of `Fin k → Mat d × Mat d` is Borel for the norm topology. -/
instance gncellsBorelSpaceNorm (k d : ℕ) :
    @BorelSpace (Fin k → Mat d × Mat d) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedAddCommGroup.toPseudoMetricSpace _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _ inferInstance)))) inferInstance := by
  have : BorelSpace ((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) := inferInstance
  exact (Pi.borelSpace : BorelSpace (Fin k → (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)))

/-- The measurable space of `Fin k → Mat d × Mat d` is Borel for the product topology. -/
instance gncellsBorelSpacePi (k d : ℕ) : BorelSpace (Fin k → Mat d × Mat d) := by
  have : BorelSpace ((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) := inferInstance
  exact (Pi.borelSpace : BorelSpace (Fin k → (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)))

end IntermittentField
