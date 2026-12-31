module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.sepChaos

/-! # `IsJointVersion`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:351`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `E'` is a version of the separable ordered chaos which is jointly measurable in `(ω, x)`
for each `t`: `E'_t(x) = E_t(x)` almost surely for all `t, x`. -/
def IsJointVersion (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ t, Measurable (Function.uncurry (E' t))) ∧
    ∀ t x, (fun ω => E' t ω x) =ᵐ[P] sepChaos hX β t x

end MatrixChaos
