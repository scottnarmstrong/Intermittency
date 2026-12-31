module

import MatrixChaos.Provider.condExp_matPairing_compLimit
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma0Sq
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compSigma
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.matPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # `condExp_matPairing_compLimit`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:266-271`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.4(iii), (e.comp.cond): for every `s > 0` and `Φ`, with
`τ := ½ γ σ₀² e^{-2s}` and `(𝖯_τ Φ)(y) := E[Φ(y + τ^{1/2} Z)]`, `Z` standard Gaussian,
`E[⟨Φ, M^comp⟩ | 𝓕_s] = ∫ (𝖯_τ Φ)(y) : E_s(y) dy` almost surely, for every `M^comp` as in (ii). -/
theorem condExp_matPairing_compLimit (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M) {s : ℝ≥0} (hs : 0 < s)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    condExp (compSigma P W 0 s) P (fun ω => matPairing Φ (M ω)) =ᵐ[P] fun ω =>
      funPairing
        (fun y => Matrix.of fun i j => ∫ z, Φ i j
          (y + Real.sqrt (1 / 2 * γ * compSigma0Sq Q * Real.exp (-2 * s)) • z)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
        (compE φ 0 s ω) :=
  by exact MatrixChaos.Provider.condExp_matPairing_compLimit hd hQ hW hγ hφ hM hs Φ

end MatrixChaos
