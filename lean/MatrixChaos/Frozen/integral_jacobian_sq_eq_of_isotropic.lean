module

import MatrixChaos.Provider.integral_jacobian_sq_eq_of_isotropic
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.IsStationaryField
public import MatrixChaos.Frozen.Defs.IsIsotropicField
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `integral_jacobian_sq_eq_of_isotropic`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:63-70`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}

/-- Lemma 2.3, first assertion: `θ := E[|Dψ(0) e|²]` does not depend on `e ∈ S^{d-1}`. -/
theorem integral_jacobian_sq_eq_of_isotropic (hd : 2 ≤ d)
    (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P) (hcent : ∀ x, ∫ ω, ψ ω x ∂P = 0)
    (hstat : IsStationaryField P ψ) (hiso : IsIsotropicField P ψ)
    (hC2 : ∀ ω, ContDiff ℝ 2 (ψ ω)) (hdiv : ∀ ω x, (jacobian (ψ ω) x).trace = 0)
    {e e' : Fin d → ℝ} (he : e ⬝ᵥ e = 1) (he' : e' ⬝ᵥ e' = 1) :
    ∫ ω, (jacobian (ψ ω) 0 *ᵥ e) ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e) ∂P =
      ∫ ω, (jacobian (ψ ω) 0 *ᵥ e') ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e') ∂P :=
  by exact MatrixChaos.Provider.integral_jacobian_sq_eq_of_isotropic hd hgauss hcent hstat hiso hC2 hdiv he he'

end MatrixChaos
