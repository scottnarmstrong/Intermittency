module

import MatrixChaos.Provider.isoTensor_quadForm
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.symTracelessPart
public import MatrixChaos.Frozen.Defs.skewPart
public import MatrixChaos.Frozen.Defs.lambdaS
public import MatrixChaos.Frozen.Defs.lambdaOmega
public import MatrixChaos.Frozen.Defs.isoTensor

/-! # `isoTensor_quadForm`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:36-59`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- Lemma 2.2(i), first sentence (e.tensor.form). -/
theorem isoTensor_quadForm (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, M i j * M k l * isoTensor d σS2 σΩ2 i j k l =
      lambdaS d σS2 * frobNorm (symTracelessPart M) ^ 2
        + lambdaOmega d σΩ2 * frobNorm (skewPart M) ^ 2 :=
  by exact MatrixChaos.Provider.isoTensor_quadForm hd hS hΩ M

end MatrixChaos
