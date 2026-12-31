module

import MatrixChaos.Provider.exists_isotropic_divFree_gaussianField
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.IsStationaryField
public import MatrixChaos.Frozen.Defs.IsIsotropicField
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `exists_isotropic_divFree_gaussianField`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:61-70`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of Lemma 2.3 and of Assumption 3.1 (not a statement of the paper): a field
satisfying all hypotheses of Lemma 2.3 exists, with smooth sample paths, a covariance
`Q_ik(z) = E[ψ_i(z) ψ_k(0)]` which vanishes for `|z| ≥ R₀`, and `θ = 1`. -/
theorem exists_isotropic_divFree_gaussianField (hd : 2 ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
      IsProbabilityMeasure P ∧ IsGaussianProcess (fun x ω => ψ ω x) P ∧
      (∀ x, ∫ ω, ψ ω x ∂P = 0) ∧ IsStationaryField P ψ ∧ IsIsotropicField P ψ ∧
      (∀ ω, ContDiff ℝ (⊤ : ℕ∞) (ψ ω)) ∧ (∀ ω x, (jacobian (ψ ω) x).trace = 0) ∧
      (∃ R₀ : ℝ, ∀ z : EuclideanSpace ℝ (Fin d), R₀ ≤ ‖z‖ →
        ∀ i k, ∫ ω, ψ ω z i * ψ ω 0 k ∂P = 0) ∧
      ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
        ∫ ω, (jacobian (ψ ω) 0 *ᵥ e) ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e) ∂P = 1 :=
  by exact MatrixChaos.Provider.exists_isotropic_divFree_gaussianField hd

end MatrixChaos
