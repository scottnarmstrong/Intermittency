module

public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.IsStationaryField
public import MatrixChaos.Frozen.Defs.IsIsotropicField
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Tensor.Gradient.Difference
import MatrixChaos.Tensor.Gradient.Isotropy
import MatrixChaos.Common.Gaussian.Isotropy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Proof of `MatrixChaos.identDistrib_jacobian_transpose`. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}

/-- Lemma 2.3, second assertion: `(Dψ(0))ᵗ` has the law of `Dψ(0)`. -/
theorem identDistrib_jacobian_transpose (hd : 2 ≤ d)
    (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P) (hcent : ∀ x, ∫ ω, ψ ω x ∂P = 0)
    (hstat : IsStationaryField P ψ) (hiso : IsIsotropicField P ψ)
    (hC2 : ∀ ω, ContDiff ℝ 2 (ψ ω)) (hdiv : ∀ ω x, (jacobian (ψ ω) x).trace = 0) :
    IdentDistrib (fun ω => (jacobian (ψ ω) 0)ᵀ) (fun ω => jacobian (ψ ω) 0) P P := by
  have hψ (ω : Ω) : DifferentiableAt ℝ (ψ ω) 0 :=
    ((hC2 ω).differentiable (by norm_num)).differentiableAt
  obtain ⟨s, _, hcov⟩ :=
    Tensor.jacobian_zero_hasCov_isoTensor hd hgauss hcent hstat hiso hψ (fun ω => hdiv ω 0)
  have hG := (Tensor.jacobian_zero_gaussian_centered hgauss hcent hψ).1
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := Matrix.transpose
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_matrix fun i j => continuous_id.matrix_elem j i }
  exact Gaussian.identDistrib_of_hasCov
    (hG.map_of_measurable L L.continuous.measurable) hG (hcov.transpose_isoTensor hd) hcov

end MatrixChaos.Provider
