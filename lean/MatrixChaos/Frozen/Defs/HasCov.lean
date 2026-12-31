module

public import MatrixChaos.Frozen.Defs.covTensor
public import MatrixChaos.Frozen.Defs.IsCentredL2

/-! # `HasCov`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:10`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- "A centred random matrix `G` has covariance `T`" (`01-statements.tex:10`): `G` is centred,
square integrable, and `E[G_ij G_kl] = T_ijkl` for all indices. -/
def HasCov (P : Measure Ω) (G : Ω → Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → Fin d → ℝ) : Prop :=
  IsCentredL2 P G ∧ covTensor P G = T

end MatrixChaos
