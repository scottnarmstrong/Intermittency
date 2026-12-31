module

public import QuenchedIntermittency.Flat.Banach.Measurable
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
public import QuenchedIntermittency.Frozen.Defs.topShellSum
public import Mathlib.MeasureTheory.Measure.Support

/-! # The property (AN*) (Definition 10.5)

Source: `sections/10-typical.tex:109-111`. The property is stated for the law of the shells, in the form
of *Quenched intermittency*'s `QuenchedIntermittency.HasPropertyAN`; the condition `f(0) ≠ 0` there is
replaced by the condition that `f` does not vanish at some point of the closed support of the law of `K_L`. -/

public section

open MeasureTheory Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 QuenchedIntermittency

namespace ScalarMultifractal

/-- **The property (AN*)** of the law `M.P` (Definition 10.5): for every integer `L ≥ 1` and every
real-analytic `f : 𝓑 → ℝ` with `f(b_*) ≠ 0` for some `b_*` in the closed support of the law of `K_L`,
`ℙ[f(K_L) = 0] = 0`. -/
@[expose] def HasPropertyANStar {d : ℕ} (M : ABKModel d) : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∀ f : SkewC2 d → ℝ, IsRealAnalytic f →
    (∃ b ∈ (M.P.toMeasure.map (topShellSum L)).support, f b ≠ 0) →
    M.P.toMeasure {ω | f (topShellSum L ω) = 0} = 0

end ScalarMultifractal
