module

import MatrixChaos.Provider.sepChaos_eq_leftBrownian
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.sepChaos

/-! # `sepChaos_eq_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:351`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Proposition 4.3(i), first sentence: for each `x`, `(E_t(x))_t` is the left Brownian motion
with covariance `𝖢` and coupling `β` driven by `X_·(x)`, which is a Brownian motion on `sl(d)`
with covariance `𝖢` ((K1) with `κ₀ = 1`). -/
theorem sepChaos_eq_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ hGx : IsSlBrownian P (fun t ω => X t ω x) σS2 σΩ2,
      ∀ t, sepChaos hX β t x = leftBrownian hGx β t :=
  by exact MatrixChaos.Provider.sepChaos_eq_leftBrownian hd hS hΩ hne hk₀ hk₀1 hX β x

end MatrixChaos
