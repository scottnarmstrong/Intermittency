module

import MatrixChaos.Provider.integral_frobNorm_sepM_sq
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.kernelK
public import MatrixChaos.Frozen.Defs.sepM
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `integral_frobNorm_sepM_sq`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:363`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Proposition 4.3(iii), last sentence:
`E[|M_t(f)|_F²] = d ∬ f(x) f(y) e^{β² c(𝖢) K_t(x,y)} dx dy` (for every jointly measurable
version, `f` bounded Borel with bounded support). -/
theorem integral_frobNorm_sepM_sq (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f)) (t : ℝ≥0) :
    Integrable (fun ω => frobNorm (sepM E' t f ω) ^ 2) P ∧ ∫ ω, frobNorm (sepM E' t f ω) ^ 2 ∂P =
      d * ∫ x, ∫ y, f x * f y * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * kernelK k₀ t x y) :=
  by exact MatrixChaos.Provider.integral_frobNorm_sepM_sq hd hS hΩ hne hk₀ hk₀1 hX β hE' hfm hfb hfs t

end MatrixChaos
