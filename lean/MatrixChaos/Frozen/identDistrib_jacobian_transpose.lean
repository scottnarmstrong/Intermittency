module

import MatrixChaos.Provider.identDistrib_jacobian_transpose
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.IsStationaryField
public import MatrixChaos.Frozen.Defs.IsIsotropicField
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `identDistrib_jacobian_transpose`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:63-70`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}

/-- Lemma 2.3, second assertion: `(Dψ(0))ᵗ` has the law of `Dψ(0)`. -/
theorem identDistrib_jacobian_transpose (hd : 2 ≤ d)
    (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P) (hcent : ∀ x, ∫ ω, ψ ω x ∂P = 0)
    (hstat : IsStationaryField P ψ) (hiso : IsIsotropicField P ψ)
    (hC2 : ∀ ω, ContDiff ℝ 2 (ψ ω)) (hdiv : ∀ ω x, (jacobian (ψ ω) x).trace = 0) :
    IdentDistrib (fun ω => (jacobian (ψ ω) 0)ᵀ) (fun ω => jacobian (ψ ω) 0) P P :=
  by exact MatrixChaos.Provider.identDistrib_jacobian_transpose hd hgauss hcent hstat hiso hC2 hdiv

end MatrixChaos
