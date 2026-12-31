module

import MatrixChaos.Provider.det_sepChaos
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.sepChaos

/-! # `det_sepChaos`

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

/-- Proposition 4.3(i), first sentence: `E_t(x) ∈ SL(d)` if `𝖢 = Ĉ`. -/
theorem det_sepChaos (hd : 2 ≤ d) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀) (β : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, (sepChaos hX β t x ω).det = 1 :=
  by exact MatrixChaos.Provider.det_sepChaos hd hk₀ hk₀1 hX β t x

end MatrixChaos
