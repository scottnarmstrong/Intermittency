module

import MatrixChaos.Provider.tendsto_sepM
public import MatrixChaos.Frozen.Defs.IsContJointVersion
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.sepM
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `tendsto_sepM`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:371`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.4(i), first sentence: if `α_β < d`, then for every bounded Borel function `f` with
bounded support, `M_t(f)` converges in `L²(P)` and almost surely as `t → ∞` to a limit `M(f)`
with `E[M(f)] = (∫ f) Id`. The limit does not depend on the version: `L²` convergence holds for
every jointly measurable version, almost sure convergence for every version which is moreover
continuous in `t`. -/
theorem tendsto_sepM (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f)) :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ,
      (∀ i j, MemLp (fun ω => L ω i j) 2 P) ∧
      (∀ E', IsJointVersion hX β E' → TendstoInL2 P (fun t : ℝ≥0 => sepM E' t f) atTop L) ∧
      (∀ E', IsContJointVersion hX β E' →
        ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => sepM E' t f ω) atTop (𝓝 (L ω))) ∧
      matrixIntegral P L = (∫ x, f x) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  by exact MatrixChaos.Provider.tendsto_sepM hd hS hΩ hne hk₀ hk₀1 hX hα hfm hfb hfs

end MatrixChaos
