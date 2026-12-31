module

import MatrixChaos.Provider.exists_isSepNoise_whiteNoise
public import MatrixChaos.Frozen.Defs.IsWhiteNoise
public import MatrixChaos.Frozen.Defs.whiteNoiseKernel
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2

/-! # `exists_isSepNoise_whiteNoise`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:342`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Definition 4.2, last sentence (`01-statements.tex:342`), the white-noise realization: if `k₀`
satisfies (K2) with `κ₀ = 1` and data `φ`, and `𝐖` is a white noise with values in `sl(d)` and
covariance `𝖢`, then `X_t(x) := ∫_0^t ∫ e^{sd/2} φ(e^s(x - z)) 𝐖(dz, ds)` has a version which is a
noise as in Definition 4.2 (continuous in `t`, with the covariance (e.sep.noise) for the kernel
`k₀`). -/
theorem exists_isSepNoise_whiteNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    {W : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsWhiteNoise P W σS2 σΩ2) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsSepNoise P X σS2 σΩ2 k₀ ∧
        ∀ t x, (fun ω => X t ω x) =ᵐ[P] W (whiteNoiseKernel φ t x) :=
  by exact MatrixChaos.Provider.exists_isSepNoise_whiteNoise hd hS hΩ hk₀ hW

end MatrixChaos
