module

public import MatrixChaos.Frozen.Defs.lambdaS
public import MatrixChaos.Frozen.Defs.lambdaOmega

/-! # `isoTensor`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:22`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- The isotropic tensor `𝖢(σ_S², σ_Ω²)` of (e.tensor), with the Kronecker deltas written as
`if`-expressions. -/
noncomputable def isoTensor (d : ℕ) (σS2 σΩ2 : ℝ) (i j k l : Fin d) : ℝ :=
  (lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (if i = k then 1 else 0) * (if j = l then 1 else 0)
    + (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 * (if i = l then 1 else 0)
      * (if j = k then 1 else 0)
    - lambdaS d σS2 / d * (if i = j then 1 else 0) * (if k = l then 1 else 0)

end MatrixChaos
