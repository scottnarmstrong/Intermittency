module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.IsStationaryField
public import MatrixChaos.Frozen.Defs.IsIsotropicField
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Tensor.Gradient.Column
import MatrixChaos.Tensor.Gradient.Isotropy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Ring

/-! Proof of `MatrixChaos.hasCov_jacobian_chat`. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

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
        (∫ ω, (jacobian (ψ ω) 0 *ᵥ e) ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e) ∂P) * chat d i j k l) := by
  have hψ (ω : Ω) : DifferentiableAt ℝ (ψ ω) 0 :=
    ((hC2 ω).differentiable (by norm_num)).differentiableAt
  obtain ⟨s, _, hcov⟩ :=
    Tensor.jacobian_zero_hasCov_isoTensor hd hgauss hcent hstat hiso hψ (fun ω => hdiv ω 0)
  rw [(Tensor.jacobian_zero_column_energy hd hcov e).2, he, mul_one]
  refine ⟨hcov.1, ?_⟩
  rw [hcov.2]
  ext i j k l
  simp only [chat, isoTensor, lambdaS, lambdaOmega]
  ring

end MatrixChaos.Provider
