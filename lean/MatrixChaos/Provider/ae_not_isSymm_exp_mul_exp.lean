module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import MatrixChaos.Commutator.Sym.Exponential
import MatrixChaos.Commutator.Sym.Gaussian
import Mathlib.Algebra.GroupWithZero.Action.Units

/-! Proof of `MatrixChaos.ae_not_isSymm_exp_mul_exp`: Proposition 5.2, last sentence: for `β ≠ 0`, `e^{β X₁} e^{β X₀}`
is almost surely not symmetric. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 5.2, last sentence: for `β ≠ 0`, `e^{β X₁} e^{β X₀}` is almost surely not
symmetric. -/
theorem ae_not_isSymm_exp_mul_exp (hd : 2 ≤ d) {σS2 κ₀ : ℝ} (hS : 0 < σS2) (hκ₀ : 0 < κ₀)
    (hG₀ : HasGaussianLaw X₀ P) (hG₁ : HasGaussianLaw X₁ P)
    (hc₀ : HasCov P X₀ (κ₀ • isoTensor d σS2 0)) (hc₁ : HasCov P X₁ (κ₀ • isoTensor d σS2 0))
    (hind : IndepFun X₀ X₁ P) (hp₀ : ∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0)
    (hp₁ : ∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) {β : ℝ} (hβ : β ≠ 0) :
    ∀ᵐ ω ∂P, ¬ (NormedSpace.exp (β • X₁ ω) * NormedSpace.exp (β • X₀ ω)).IsSymm := by
  filter_upwards [Commutator.ae_not_commute_of_hasCov_isoTensor hd hS hκ₀ hG₀ hG₁ hc₀ hc₁ hind]
    with ω hω hsymm
  have h := Commutator.commute_of_isSymm_exp_mul
    (IsSymm.smul (hp₁ ω).1 β) (IsSymm.smul (hp₀ ω).1 β) hsymm
  exact hω ((Commute.smul_left_iff₀ hβ).mp ((Commute.smul_right_iff₀ hβ).mp h))

end MatrixChaos.Provider
