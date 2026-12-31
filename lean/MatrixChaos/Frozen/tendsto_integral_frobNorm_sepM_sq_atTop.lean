module

import MatrixChaos.Provider.tendsto_integral_frobNorm_sepM_sq_atTop
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.sepM
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `tendsto_integral_frobNorm_sepM_sq_atTop`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:372`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.4(ii): if `k₀ ≥ 0` and `α_β ≥ d`, then `E[|M_t(f)|_F²] → ∞` as `t → ∞` for every
bounded Borel function `f` with bounded support which is not almost everywhere zero. -/
theorem tendsto_integral_frobNorm_sepM_sq_atTop (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀0 : ∀ z, 0 ≤ k₀ z) {β : ℝ}
    (hα : (d : ℝ) ≤ β ^ 2 * tensorC σS2 σΩ2)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f))
    (hf0 : ¬ f =ᵐ[volume] 0) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, frobNorm (sepM E' t f ω) ^ 2 ∂P) atTop atTop :=
  by exact MatrixChaos.Provider.tendsto_integral_frobNorm_sepM_sq_atTop hd hS hΩ hne hk₀ hk₀1 hX hk₀0 hα hE' hfm hfb hfs hf0

end MatrixChaos
