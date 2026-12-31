module

import MatrixChaos.Provider.integral_matPairing_compLimit_and_ae_divFree
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.matPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `integral_matPairing_compLimit_and_ae_divFree`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:265`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.4(ii), second sentence: every such `M^comp` satisfies
`E[⟨Φ, M^comp⟩] = ∫ tr Φ(x) dx` for every `Φ`, and almost surely `⟨v, M^comp e⟩ = 0` for all
`e ∈ ℝ^d` and all divergence-free `v ∈ C_c^∞(ℝ^d; ℝ^d)`. -/
theorem integral_matPairing_compLimit_and_ae_divFree (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M) :
    (∀ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ∫ ω, matPairing Φ (M ω) ∂P = ∫ x, ∑ i, Φ i i x) ∧
    ∀ᵐ ω ∂P, ∀ (e : Fin d → ℝ)
      (v : Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
      (∀ x, (jacobian (fun z i => v i z) x).trace = 0) →
        matPairing (fun i j => e j • v i) (M ω) = 0 :=
  by exact MatrixChaos.Provider.integral_matPairing_compLimit_and_ae_divFree hd hQ hW hγ hφ hM

end MatrixChaos
