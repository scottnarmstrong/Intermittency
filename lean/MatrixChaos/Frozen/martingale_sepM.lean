module

import MatrixChaos.Provider.martingale_sepM
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.sepM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Martingale.Basic

/-! # `martingale_sepM`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:352`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Proposition 4.3(ii): for every bounded Borel function `f` with bounded support,
`(M_t(f))_{t ≥ 0}` is a martingale (entrywise) with respect to `(𝓕_t)`,
`𝓕_t = σ(X_s(x) : s ≤ t, x ∈ ℝ^d)` augmented by the `P`-null sets, and
`E[M_t(f)] = (∫ f) Id`; for every jointly measurable version `E'`. -/
theorem martingale_sepM (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f)) :
    (∀ i j, Martingale (fun t ω => sepM E' t f ω i j)
      (augmentedFiltration P X fun t => measurable_pi_iff.2 (hX.measurable t)) P) ∧
    ∀ t, matrixIntegral P (sepM E' t f) = (∫ x, f x) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  by exact MatrixChaos.Provider.martingale_sepM hd hS hΩ hne hk₀ hk₀1 hX β hE' hfm hfb hfs

end MatrixChaos
