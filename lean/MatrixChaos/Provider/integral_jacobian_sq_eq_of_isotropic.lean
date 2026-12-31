module

public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.IsStationaryField
public import MatrixChaos.Frozen.Defs.IsIsotropicField
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Tensor.Gradient.Column
import MatrixChaos.Tensor.Gradient.Isotropy
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Proof of `MatrixChaos.integral_jacobian_sq_eq_of_isotropic`. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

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
      ∫ ω, (jacobian (ψ ω) 0 *ᵥ e') ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e') ∂P := by
  have hψ (ω : Ω) : DifferentiableAt ℝ (ψ ω) 0 :=
    ((hC2 ω).differentiable (by norm_num)).differentiableAt
  obtain ⟨s, _, hcov⟩ :=
    Tensor.jacobian_zero_hasCov_isoTensor hd hgauss hcent hstat hiso hψ (fun ω => hdiv ω 0)
  rw [(Tensor.jacobian_zero_column_energy hd hcov e).2,
    (Tensor.jacobian_zero_column_energy hd hcov e').2, he, he']

end MatrixChaos.Provider
