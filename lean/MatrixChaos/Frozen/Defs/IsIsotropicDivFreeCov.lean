module

public import MatrixChaos.Frozen.Defs.IsIsotropicField
public import MatrixChaos.Frozen.Defs.IsStationaryField
public import MatrixChaos.Frozen.Defs.jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `IsIsotropicDivFreeCov`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:209-212`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Assumption 3.1 (`01-statements.tex:211`): `Q : ℝ^d → ℝ^{d×d}` is the covariance
`Q_ik(z) = E[ψ_i(z) ψ_k(0)]` of a centred, stationary and isotropic Gaussian vector field `ψ` on `ℝ^d` with
smooth sample paths and `div ψ = 0`, such that `Q(z) = 0` for `|z| ≥ R₀`, for some `R₀ < ∞`, and
`E[|Dψ(0) e|²] = 1` for `e ∈ S^{d-1}`. The field lives on some probability space; smoothness and `div ψ = 0`
hold for every `ω` (the conventions of `exists_isotropic_divFree_gaussianField`, which is the non-vacuity of
this assumption). -/
def IsIsotropicDivFreeCov (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
      IsProbabilityMeasure P ∧ IsGaussianProcess (fun x ω => ψ ω x) P ∧
      (∀ x, ∫ ω, ψ ω x ∂P = 0) ∧ IsStationaryField P ψ ∧ IsIsotropicField P ψ ∧
      (∀ ω, ContDiff ℝ (⊤ : ℕ∞) (ψ ω)) ∧ (∀ ω x, (jacobian (ψ ω) x).trace = 0) ∧
      (∀ z i k, Q z i k = ∫ ω, ψ ω z i * ψ ω 0 k ∂P) ∧
      ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
        ∫ ω, (jacobian (ψ ω) 0 *ᵥ e) ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e) ∂P = 1) ∧
  ∃ R₀ : ℝ, ∀ z : EuclideanSpace ℝ (Fin d), R₀ ≤ ‖z‖ → Q z = 0

end MatrixChaos
