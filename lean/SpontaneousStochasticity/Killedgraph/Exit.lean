module

public import SpontaneousStochasticity.Interfaces.Killedgraph
import MarkovProcess.Path.ExitTimeShift

/-! # The stopping time and Borel observable for first exit -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Homogenization MarkovProcess MeasureTheory
open Interfaces.Killedgraph
open scoped ENNReal NNReal

/-- Exit from the open triadic cube is a stopping time, and the survival-restricted
observable is Borel. This clause is unconditional. -/
theorem killedGraphExitMeasurableStmt_cond : killedGraphExitMeasurableStmt := by
  intro d M
  refine ⟨ContinuousPath.isStoppingTime_exitTime _ (triadicCube d M).isOpen, ?_⟩
  intro t f hf _ _
  exact (hf.comp (ContinuousPath.continuous_eval t).measurable).ite
    (ContinuousPath.measurableSet_lt_exitTime _ (triadicCube d M).isOpen t) measurable_const

end SpontaneousStochasticity.Killedgraph
