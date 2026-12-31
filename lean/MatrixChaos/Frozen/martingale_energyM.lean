module

import MatrixChaos.Provider.martingale_energyM
public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `martingale_energyM`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:390`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.5(i), first sentence: for `σ_S² > 0`, `β ≠ 0` and every bounded Borel function
`f ≥ 0` with bounded support, `(∫ f d𝓜_t)_{t ≥ 0}` is a martingale (entrywise, for `(𝓕_t)`
augmented by the null sets) with values in `Sym₊(d)` and mean `(∫ f) Id`; for every jointly
measurable version `E'`. -/
theorem martingale_energyM (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    (hβ : β ≠ 0) {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f))
    (hf0 : ∀ x, 0 ≤ f x) :
    (∀ i j, Martingale (fun t ω => energyM σS2 σΩ2 β E' t f ω i j)
      (augmentedFiltration P X fun t => measurable_pi_iff.2 (hX.measurable t)) P) ∧
    (∀ t, ∀ᵐ ω ∂P, (energyM σS2 σΩ2 β E' t f ω).PosSemidef) ∧
    ∀ t, matrixIntegral P (energyM σS2 σΩ2 β E' t f) =
      (∫ x, f x) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  by exact MatrixChaos.Provider.martingale_energyM hd hS hΩ hk₀ hk₀1 hX hβ hE' hfm hfb hfs hf0

end MatrixChaos
