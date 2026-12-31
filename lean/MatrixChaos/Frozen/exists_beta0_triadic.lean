module

import MatrixChaos.Provider.exists_beta0_triadic
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.alphaDisc

/-! # `exists_beta0_triadic`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:456`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos

variable {d : ℕ}

/-- Proposition 4.10(ii): there is `β₀ = β₀(d, κ₀) > 0` such that, for `𝖢 = Ĉ` and every
kernel which satisfies (K2) with constant `κ₀`, `m_β > 0` and `α_β^disc < d` for
`0 < |β| < β₀`. -/
theorem exists_beta0_triadic (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2 k₀ κ₀ φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsTriadicNoise P X (1 / 2) (1 / 2) k₀ →
      ∀ β : ℝ, 0 < |β| → |β| < β₀ → 0 < mBeta P X β ∧ alphaDisc P X β < d :=
  by exact MatrixChaos.Provider.exists_beta0_triadic hd κ₀

end MatrixChaos
