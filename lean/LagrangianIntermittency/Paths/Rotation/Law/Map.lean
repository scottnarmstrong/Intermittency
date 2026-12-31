module

public import LagrangianIntermittency.Paths.Rotation.Sandwich.Weak
public import SpontaneousStochasticity.Pathtest.Tests

/-!
# Rotating a path (*Lagrangian intermittency*, Lemma 7.2, 07:13–21)

`rotPath R w = Rᵗ ∘ w`.  Path tests of a rotated path are path tests of the rotated data, and the
image of a path law under `rotPath R` is again a path law.
-/

public section

open MeasureTheory Homogenization MarkovProcess SpontaneousStochasticity Pathtest
open scoped BoundedContinuousFunction

namespace LagrangianIntermittency.Paths

variable {d k : ℕ}

/-- The path `Rᵗ ∘ w`. -/
@[expose] def rotPath (R : Mat d) (w : ContinuousPath (Vec d)) : ContinuousPath (Vec d) :=
  (rotVecMap R).comp w

/-- Pointwise form of `rotPath`. -/
theorem rotPath_apply (R : Mat d) (w : ContinuousPath (Vec d)) (t : NNReal) :
    rotPath R w t = matVecMul (matTranspose R) (w t) := rfl

/-- `rotPath R` is continuous for the compact-open topology. -/
theorem continuous_rotPath (R : Mat d) : Continuous (rotPath (d := d) R) :=
  ContinuousMap.continuous_postcomp _

/-- `rotPath R` is measurable (it is continuous for the Borel structure). -/
theorem measurable_rotPath (R : Mat d) : Measurable (rotPath (d := d) R) :=
  (continuous_rotPath R).measurable

/-- The data of a path test, rotated by `Rᵗ`. -/
@[expose] def rotData (R : Mat d) (f : Fin k → Vec d →ᵇ ℝ) : Fin k → Vec d →ᵇ ℝ :=
  fun i => (f i).compContinuous (rotVecMap R)



end LagrangianIntermittency.Paths
