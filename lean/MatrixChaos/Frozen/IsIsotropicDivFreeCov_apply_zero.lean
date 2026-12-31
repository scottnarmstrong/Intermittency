module

import MatrixChaos.Provider.IsIsotropicDivFreeCov_apply_zero
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma0Sq

/-! # `IsIsotropicDivFreeCov.apply_zero`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:209-212`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Assumption 3.1, last sentence: `σ₀² > 0` and `Q(0) = σ₀² Id`. -/
theorem IsIsotropicDivFreeCov.apply_zero (hd : 2 ≤ d)
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q) :
    Q 0 = compSigma0Sq Q • (1 : Matrix (Fin d) (Fin d) ℝ) ∧ 0 < compSigma0Sq Q :=
  by exact MatrixChaos.Provider.IsIsotropicDivFreeCov.apply_zero hd hQ

end MatrixChaos
