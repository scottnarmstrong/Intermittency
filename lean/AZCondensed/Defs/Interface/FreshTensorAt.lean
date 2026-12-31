module

public import AZCondensed.Frozen.Defs.freshTensor
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue

/-! Interior pointwise evaluation of the fresh tensor. -/

@[expose] public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported (shrinkingAverageLimit)
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

/-- The interior pointwise evaluation of the existing weak-gradient fresh
tensor, by shrinking spatial averages. -/
noncomputable def freshTensorAt (M : ABKModel d) (z : Vec d) (m : ℤ)
    (g : ℕ) (ω : ℤ → ShellField d) (x : cube z m) : Mat d :=
  fun i j ↦ shrinkingAverageLimit (fun y ↦ freshTensor M z m g ω y i j) x.1

end AZCondensed
