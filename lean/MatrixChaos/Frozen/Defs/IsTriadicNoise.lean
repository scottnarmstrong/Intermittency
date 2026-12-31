module

public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # `IsTriadicNoise`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:441-449`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The fields of Definition 4.9 (`01-statements.tex:443`): `(X_k)_{k ≥ 0}` are independent centred stationary
Gaussian fields on `ℝ^d` with values in `sl(d)` and `E[(X_k(x))_ij (X_k(y))_i'j'] = 𝖢_iji'j' k₀(3^k (x - y))`,
with `𝖢 = 𝖢(σ_S², σ_Ω²)`. -/
structure IsTriadicNoise (P : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σS2 σΩ2 : ℝ)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- The fields `X_k`, `k ≥ 0`, are independent. -/
  indep : iIndepFun X P
  /-- Each `X_k` is a Gaussian field. -/
  gaussian : ∀ k, IsGaussianProcess (fun x ω => X k ω x) P
  /-- Each `X_k` is centred. -/
  centred : ∀ k x i j, ∫ ω, X k ω x i j ∂P = 0
  /-- Each `X_k` is stationary. -/
  stationary : ∀ k (z : EuclideanSpace ℝ (Fin d)),
    IdentDistrib (fun ω x => X k ω (x + z)) (X k) P P
  /-- The values lie in `sl(d)`. -/
  traceless : ∀ k ω x, (X k ω x).trace = 0
  /-- The covariance. -/
  cov : ∀ k x y i j i' j', ∫ ω, X k ω x i j * X k ω y i' j' ∂P =
    isoTensor d σS2 σΩ2 i j i' j' * k₀ ((3 : ℝ) ^ k • (x - y))

end MatrixChaos
