module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma0Sq
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MatrixChaos.Composition.Law.Position.Laws
import MatrixChaos.Frozen.IsIsotropicDivFreeCov_apply_zero
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! Proof of `MatrixChaos.hasLaw_compFlow_sub`: the `φ` conjunct is `IsCompFlow.hasLaw_sub` (exact
Gaussian Euler laws and `L²` limits); the `ψ̄ = compInvFlow` conjunct needs the `L²` convergence of
the backward Euler schemes (`tendsto_compEulerBack`) and `Q 0 = σ₀² Id`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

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
  ⟨hasLaw_compInvFlow_sub_of_tendsto hd hQ hW (IsIsotropicDivFreeCov.apply_zero hd hQ) hγ hst x
      (MatrixChaos.tendsto_compEulerBack hd hQ hW continuous_const hφ hst x).1,
    hφ.hasLaw_sub hd hQ hW (IsIsotropicDivFreeCov.apply_zero hd hQ) hγ hst x⟩

end MatrixChaos.Provider
