module

import MatrixChaos.Provider.indepFun_symTracelessPart_skewPart
public import MatrixChaos.Frozen.Defs.symTracelessPart
public import MatrixChaos.Frozen.Defs.skewPart
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-! # `indepFun_symTracelessPart_skewPart`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:36-59`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Lemma 2.2(i), third sentence: `S_G` and `Ω_G` are independent. -/
theorem indepFun_symTracelessPart_skewPart (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hG : HasGaussianLaw G P) (hcov : HasCov P G (isoTensor d σS2 σΩ2)) :
    IndepFun (fun ω => symTracelessPart (G ω)) (fun ω => skewPart (G ω)) P :=
  by exact MatrixChaos.Provider.indepFun_symTracelessPart_skewPart hd hS hΩ hG hcov

end MatrixChaos
