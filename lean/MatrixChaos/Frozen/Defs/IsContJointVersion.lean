module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise

/-! # `IsContJointVersion`

Source: *Matrix multiplicative chaos*, `sections/08-pf-separable.tex:12`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `E'` is a version of the separable ordered chaos which is jointly measurable in
`(ω, t, x)` and continuous in `t` for every `(ω, x)` (the version constructed in the proof of
Proposition 4.3(i), 08:12; pathwise statements in `t` are made for every such version). -/
def IsContJointVersion (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Measurable (fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) => E' p.2.1 p.1 p.2.2) ∧
    (∀ ω x, Continuous fun t => E' t ω x) ∧ IsJointVersion hX β E'

end MatrixChaos
