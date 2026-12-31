module

import MatrixChaos.Provider.tendsto_triadicM
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.alphaDisc
public import MatrixChaos.Frozen.Defs.triadicM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `tendsto_triadicM`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:455`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

variable (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

variable {P X}

/-- Proposition 4.10(i), second sentence, the part of Theorem 4.4(i) on `M(f)`: if `m_β ≠ 0`
and `α_β^disc < d`, then `M_N^disc(f)` converges in `L²(P)` and almost surely, as `N → ∞`, to a
limit with mean `(∫ f) Id`. -/
theorem tendsto_triadicM (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (β : ℝ) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK1 k₀) [IsProbabilityMeasure P] (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hXm : ∀ k, Measurable (Function.uncurry (X k))) (hm : mBeta P X β ≠ 0)
    (hα : alphaDisc P X β < d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    (hfs : Bornology.IsBounded (Function.support f)) :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ,
      (∀ i j, MemLp (fun ω => L ω i j) 2 P) ∧
      (∀ i j, Tendsto (fun N => eLpNorm (fun ω => triadicM P X β N f ω i j - L ω i j) 2 P)
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun N => triadicM P X β N f ω) atTop (𝓝 (L ω))) ∧
      matrixIntegral P L = (∫ x, f x) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  by exact MatrixChaos.Provider.tendsto_triadicM hd hS hΩ hne β hk₀ hX hXm hm hα hfm hfb hfs

end MatrixChaos
