module

public import MatrixChaos.Frozen.Defs.crvCov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.BrownianMotion.Basic

/-! # `IsCRVField`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:495-500`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `X` is a field `X^ε` of [CRV13] (`01-statements.tex:497`): a centred stationary Gaussian field on `ℝ^d`
with values in `Sym(d)` and the covariance `crvCov θ ⊗ K_ε`. -/
structure IsCRVField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (θ : ℝ)
    (Keps : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- `X` is jointly measurable in `(ω, x)` (so that `μ^ε(A)` is a genuine integral); in particular each
  `X(x)` is a random matrix. -/
  measurable : Measurable (Function.uncurry X)
  /-- `X` is a Gaussian field. -/
  gaussian : IsGaussianProcess (fun x ω => X ω x) P
  /-- `X` is centred. -/
  centred : ∀ x i j, ∫ ω, X ω x i j ∂P = 0
  /-- `X` is stationary. -/
  stationary : ∀ z : EuclideanSpace ℝ (Fin d), IdentDistrib (fun ω x => X ω (x + z)) X P P
  /-- Values in `Sym(d)`. -/
  symm : ∀ ω x, (X ω x)ᵀ = X ω x
  /-- The covariance. -/
  cov : ∀ x y i j k l, i ≤ j → k ≤ l →
    ∫ ω, X ω x i j * X ω y k l ∂P = crvCov θ i j k l * Keps (x - y)

end MatrixChaos
