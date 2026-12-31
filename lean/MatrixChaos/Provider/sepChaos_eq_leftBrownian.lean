module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.sepChaos
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.sepChaos_spec

/-! Proof of `MatrixChaos.sepChaos_eq_leftBrownian`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Proposition 4.3(i), first sentence: for each `x`, `(E_t(x))_t` is the left Brownian motion
with covariance `𝖢` and coupling `β` driven by `X_·(x)`, which is a Brownian motion on `sl(d)`
with covariance `𝖢` ((K1) with `κ₀ = 1`). -/
theorem sepChaos_eq_leftBrownian (_hd : 2 ≤ d) (_hS : 0 ≤ σS2) (_hΩ : 0 ≤ σΩ2)
    (_hne : (σS2, σΩ2) ≠ (0, 0)) (_hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ hGx : IsSlBrownian P (fun t ω => X t ω x) σS2 σΩ2,
      ∀ t, sepChaos hX β t x = leftBrownian hGx β t := by
  -- The pointwise Brownian identification needs only the normalization.
  let hGx := hX.isSlBrownian_apply hk₀1 x
  exact ⟨hGx, fun t => (leftBrownian_spec hGx β t).2 _ (sepChaos_spec hX β t x).1⟩

end MatrixChaos.Provider
