module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `IsCentredGaussianProcess`

Source: *Quenched intermittency*, `sections/01-statements.tex:179-180, sections/01-statements.tex:231`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- A centred Gaussian process: all finite-dimensional laws Gaussian (Mathlib's
`IsGaussianProcess`), every value of mean zero. Applied to the point values of a random field it is
"a centred Gaussian random field" (`01-statements.tex:179, 180, 231`). -/
@[expose] def IsCentredGaussianProcess {Ω T : Type*} [MeasurableSpace Ω] (X : T → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  IsGaussianProcess X P ∧ ∀ t : T, ∫ ω, X t ω ∂P = 0

end

end QuenchedIntermittency
