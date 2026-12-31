module

public import MatrixChaos.Frozen.Defs.whiteNoiseMeasure
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `IsWhiteNoise`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:342`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A white noise on `ℝ^d × [0, ∞)` with values in `sl(d)` and covariance `𝖢 = 𝖢(σ_S², σ_Ω²)`
(Definition 4.2, `01-statements.tex:342`), given by its stochastic integrals
`𝐖(g) = ∫∫ g(z, s) 𝐖(dz, ds)`: on the square-integrable `g`, a centred Gaussian family of random
matrices of trace zero with `E[𝐖(g)_ij 𝐖(g')_kl] = 𝖢_ijkl ∫ g g' dz ds`. -/
structure IsWhiteNoise (P : Measure Ω)
    (W : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → Ω → Matrix (Fin d) (Fin d) ℝ)
    (σS2 σΩ2 : ℝ) : Prop where
  /-- Each `𝐖(g)` is a random matrix. -/
  measurable : ∀ g, MemLp g 2 (whiteNoiseMeasure d) → Measurable (W g)
  /-- `(𝐖(g))_g` is a Gaussian process indexed by the square-integrable `g`. -/
  gaussian : IsGaussianProcess (fun g : {g // MemLp g 2 (whiteNoiseMeasure d)} => W g.1) P
  /-- Centred. -/
  centred : ∀ g, MemLp g 2 (whiteNoiseMeasure d) → ∀ i j, ∫ ω, W g ω i j ∂P = 0
  /-- Values in `sl(d)`. -/
  traceless : ∀ g, MemLp g 2 (whiteNoiseMeasure d) → ∀ ω, (W g ω).trace = 0
  /-- The covariance. -/
  cov : ∀ g g', MemLp g 2 (whiteNoiseMeasure d) → MemLp g' 2 (whiteNoiseMeasure d) →
    ∀ i j k l, ∫ ω, W g ω i j * W g' ω k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ p, g p * g' p ∂(whiteNoiseMeasure d)

end MatrixChaos
