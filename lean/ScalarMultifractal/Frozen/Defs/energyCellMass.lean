module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # `energyCellMass`

Source: *The multifractal structure*, `sections/01-setting.tex:10-12`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

@[expose] def energyCellMass (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    (A : VectorMeasure (Vec d) (Mat d)) (E : Set (Vec d)) : ℝ≥0∞ :=
  match s with
  | none => ENNReal.ofReal (Matrix.trace (A E))
  | some ξ => ENNReal.ofReal (vecDot ξ.1 (matVecMul (A E) ξ.1))

end

end ScalarMultifractal
