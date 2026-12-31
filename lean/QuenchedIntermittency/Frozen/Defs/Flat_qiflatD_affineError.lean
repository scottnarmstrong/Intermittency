module

public import AnomalousScaling.Frozen.Defs.solutionZeroTrace
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import SpontaneousStochasticity.Frozen.Defs.ShellSequence

/-! # `Flat.qiflatD_affineError`

Source: *Quenched intermittency*, `sections/07-flat.tex:31-38`. -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- The (L^2(D)) error from removing the shells above cutoff (-L), in one coordinate. -/
@[expose] def qiflatD_affineError (ν : {v : ℝ // 0 < v}) (L : ℕ) (ω : ℤ → ShellField d)
    (i : Fin d) : ℝ≥0∞ :=
  ENNReal.ofReal ‖ZeroTraceSobolev.toL2
    (solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 (-(L : ℤ)) ω)
      (coeffField_isUniformlyElliptic ν.2 (-(L : ℤ)) ω (cube_isDomain 0 0).2.1) (basisVec i) 0)‖

end QuenchedIntermittency.Flat
