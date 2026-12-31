module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Process.Filtration

/-! # `IsContinuousVersion`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:75-83`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `Y` is a version of the family of classes `H` which is continuous in `t` for every `ω`:
each `Y_t` is measurable and `Y_t = H_t` almost surely. -/
def IsContinuousVersion (P : Measure Ω) (Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (H : ℝ≥0 → Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous fun t => Y t ω) ∧ ∀ t, Y t =ᵐ[P] H t

end MatrixChaos
