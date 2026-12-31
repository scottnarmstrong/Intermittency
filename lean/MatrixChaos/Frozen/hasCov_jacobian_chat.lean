module

import MatrixChaos.Provider.hasCov_jacobian_chat
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.IsStationaryField
public import MatrixChaos.Frozen.Defs.IsIsotropicField
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `hasCov_jacobian_chat`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:63-70`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}

/-- Lemma 2.3, (e.gradcov): `Dψ(0)` is a centred square-integrable random matrix and
`E[∂_j ψ_i(0) ∂_l ψ_k(0)] = θ Ĉ_ijkl` with `θ = E[|Dψ(0) e|²]` for any `e ∈ S^{d-1}`. -/
theorem hasCov_jacobian_chat (hd : 2 ≤ d)
    (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P) (hcent : ∀ x, ∫ ω, ψ ω x ∂P = 0)
    (hstat : IsStationaryField P ψ) (hiso : IsIsotropicField P ψ)
    (hC2 : ∀ ω, ContDiff ℝ 2 (ψ ω)) (hdiv : ∀ ω x, (jacobian (ψ ω) x).trace = 0)
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    HasCov P (fun ω => jacobian (ψ ω) 0)
      (fun i j k l =>
        (∫ ω, (jacobian (ψ ω) 0 *ᵥ e) ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e) ∂P) * chat d i j k l) :=
  by exact MatrixChaos.Provider.hasCov_jacobian_chat hd hgauss hcent hstat hiso hC2 hdiv he

end MatrixChaos
