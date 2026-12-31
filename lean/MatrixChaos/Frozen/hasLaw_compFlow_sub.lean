module

import MatrixChaos.Provider.hasLaw_compFlow_sub
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma0Sq
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # `hasLaw_compFlow_sub`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:246-252`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.3(iii), (e.comp.onepoint), first part: for `s ≤ t` and `x`,
`Y_{s,t}(x) - x` and `φ_{s,t}(x) - x` have the law `𝒩(0, ½ γ σ₀² (e^{-2s} - e^{-2t}) Id)`, the
image of the standard Gaussian of `ℝ^d` under `z ↦ (½ γ σ₀² (e^{-2s} - e^{-2t}))^{1/2} z`. -/
theorem hasLaw_compFlow_sub (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω => compInvFlow φ s t ω x - x)
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z =>
          Real.sqrt (1 / 2 * γ * compSigma0Sq Q * (Real.exp (-2 * s) - Real.exp (-2 * t))) • z)
        P ∧
      HasLaw (fun ω => φ s t ω x - x)
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z =>
          Real.sqrt (1 / 2 * γ * compSigma0Sq Q * (Real.exp (-2 * s) - Real.exp (-2 * t))) • z)
        P :=
  by exact MatrixChaos.Provider.hasLaw_compFlow_sub hd hQ hW hγ hφ hst x

end MatrixChaos
