module

import MatrixChaos.Provider.not_isTightMeasureSet_sepM
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.sepM
public import Mathlib.MeasureTheory.Measure.Tight

/-! # `not_isTightMeasureSet_sepM`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:426`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.6(i), last sentence: for `d ≤ γ < d(d + 2)/2`, `(M_t(f))_{t ≥ 0}` is not tight if
`f ∈ C_c(ℝ^d)` is nonnegative and not zero. -/
theorem not_isTightMeasureSet_sepM (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ) {β : ℝ} (hγ : (d : ℝ) ≤ β ^ 2)
    (hγ' : β ^ 2 < d * (d + 2) / 2) (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) (hf : f ≠ 0) :
    ¬ IsTightMeasureSet (Set.range fun t : ℝ≥0 => P.map (sepM E' t f)) :=
  by exact MatrixChaos.Provider.not_isTightMeasureSet_sepM hd hk₀ hrad hγ hγ' hX hE' hfc hfs hf0 hf

end MatrixChaos
