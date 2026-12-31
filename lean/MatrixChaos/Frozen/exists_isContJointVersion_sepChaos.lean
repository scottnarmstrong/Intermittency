module

import MatrixChaos.Provider.exists_isContJointVersion_sepChaos
public import MatrixChaos.Frozen.Defs.IsContJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1

/-! # `exists_isContJointVersion_sepChaos`

Source: *Matrix multiplicative chaos*, `sections/08-pf-separable.tex:12`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Proof of Proposition 4.3(i), 08:12: the separable ordered chaos has a version which is
measurable in `(ω, t, x)` and continuous in `t`. -/
theorem exists_isContJointVersion_sepChaos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsContJointVersion hX β E' :=
  by exact MatrixChaos.Provider.exists_isContJointVersion_sepChaos hd hS hΩ hne hk₀ hk₀1 hX β

end MatrixChaos
