module

public import IntermittentField.Frozen.Defs.designPairLaw

/-! # Borel structure on tuples of matrices

The lemmas of this folder need `BorelSpace` on the carriers `Mat d`, `Fin r → Mat d` and
`(Fin r → Mat d) × (Fin r → Mat d)` of the statements, with the topology of the elementwise matrix norms
(`open scoped Matrix.Norms.Elementwise`), which is where `[NormedAddCommGroup E]`
looks for it. The measurable space of `Mat d` is the product one of `Fin d → Fin d → ℝ` and the
topology is the product topology, so these hold by Mathlib's product instances; the instances are
stated for the topology that the norm instance induces (`instBorelSpaceMatNorm`, `instBorelSpaceFinMat`,
`instBorelSpaceFinMatProd`, used with the `[NormedAddCommGroup E] [BorelSpace E]` lemmas) and for the product topology (`…Pi`). -/

public section

open MeasureTheory Homogenization
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

/-- The measurable space of `Mat d` is Borel for the norm topology. -/
instance instBorelSpaceMatNorm (d : ℕ) :
    @BorelSpace (Mat d) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedAddCommGroup.toPseudoMetricSpace _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _ inferInstance)))) inferInstance :=
  inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))

/-- The measurable space of `Fin r → Mat d` is Borel for the norm topology. -/
instance instBorelSpaceFinMat (r d : ℕ) :
    @BorelSpace (Fin r → Mat d) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedAddCommGroup.toPseudoMetricSpace _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _ inferInstance)))) inferInstance :=
  inferInstanceAs (BorelSpace (Fin r → Fin d → Fin d → ℝ))

/-- The measurable space of `(Fin r → Mat d) × (Fin r → Mat d)` is Borel for the norm topology. -/
instance instBorelSpaceFinMatProd (r d : ℕ) :
    @BorelSpace ((Fin r → Mat d) × (Fin r → Mat d)) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedAddCommGroup.toPseudoMetricSpace _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _ inferInstance)))) inferInstance :=
  inferInstanceAs (BorelSpace ((Fin r → Fin d → Fin d → ℝ) × (Fin r → Fin d → Fin d → ℝ)))

/-- The measurable space of `Fin r → Mat d` is Borel for the product topology (the one that
`BoundedContinuousFunction` and `Continuous` see in the statements). -/
instance instBorelSpaceFinMatPi (r d : ℕ) : BorelSpace (Fin r → Mat d) :=
  inferInstanceAs (BorelSpace (Fin r → Fin d → Fin d → ℝ))

/-- The measurable space of `(Fin r → Mat d) × (Fin r → Mat d)` is Borel for the product
topology. -/
instance instBorelSpaceFinMatProdPi (r d : ℕ) :
    BorelSpace ((Fin r → Mat d) × (Fin r → Mat d)) :=
  inferInstanceAs (BorelSpace ((Fin r → Fin d → Fin d → ℝ) × (Fin r → Fin d → Fin d → ℝ)))

end IntermittentField
