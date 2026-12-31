module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import SpontaneousStochasticity.Frozen.Defs.OpenCube

/-! # `incrementStructureFn`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:340`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter TopologicalSpace
open SpontaneousStochasticity
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `I_{B,v}(r,p;u) = ⨍_B |u(x + r v) − u(x)|^p dx` (`01-statements.tex:338-342`, `e.H.inc`), in
`ℝ≥0∞`. -/
@[expose] def incrementStructureFn (B : Set (Vec d)) (v : Vec d) (r p : ℝ) (u : Vec d → ℝ) :
    ℝ≥0∞ :=
  ⨍⁻ x in B, ENNReal.ofReal (|u (x + r • v) - u x| ^ p) ∂volume

end

end LagrangianIntermittency
