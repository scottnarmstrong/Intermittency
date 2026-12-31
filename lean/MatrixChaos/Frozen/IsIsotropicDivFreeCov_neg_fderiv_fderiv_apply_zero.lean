module

import MatrixChaos.Provider.IsIsotropicDivFreeCov_neg_fderiv_fderiv_apply_zero
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.chat

/-! # `IsIsotropicDivFreeCov.neg_fderiv_fderiv_apply_zero`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:211`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Assumption 3.1, by Lemma 2.3 (`01-statements.tex:211`): the normalization `E[|Dψ(0) e|²] = 1`
gives `-∂_j ∂_l Q_ik(0) = Ĉ_ijkl` for all indices. -/
theorem IsIsotropicDivFreeCov.neg_fderiv_fderiv_apply_zero (hd : 2 ≤ d)
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q)
    (i j k l : Fin d) :
    -fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z (EuclideanSpace.single l 1)) 0
        (EuclideanSpace.single j 1) = chat d i j k l :=
  by exact MatrixChaos.Provider.IsIsotropicDivFreeCov.neg_fderiv_fderiv_apply_zero hd hQ i j k l

end MatrixChaos
