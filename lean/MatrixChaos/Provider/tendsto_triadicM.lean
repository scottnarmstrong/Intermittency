module

public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.alphaDisc
public import MatrixChaos.Frozen.Defs.triadicM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Triadic.Limit.Moment
import MatrixChaos.Triadic.Mart.Convergence
import MatrixChaos.Common.Euler.Moments.Limit

/-! Proof of `MatrixChaos.tendsto_triadicM`: Proposition 4.10(i), second sentence: for `m_β ≠ 0` and `α_β^disc < d`,
`M_N^disc(f)` converges in `L²` and almost surely to a limit with mean `(∫ f) Id`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

variable (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

variable {P X}

/-- Proposition 4.10(i), second sentence, the part of Theorem 4.4(i) on `M(f)`: if `m_β ≠ 0`
and `α_β^disc < d`, then `M_N^disc(f)` converges in `L²(P)` and almost surely, as `N → ∞`, to a
limit with mean `(∫ f) Id`. -/
theorem tendsto_triadicM (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (_hS : 0 ≤ σS2) (_hΩ : 0 ≤ σΩ2)
    (_hne : (σS2, σΩ2) ≠ (0, 0)) (β : ℝ) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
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
      matrixIntegral P L = (∫ x, f x) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨hmart, hmean⟩ := Triadic.martingale_and_mean_triadicM hd hX hXm hm hfm hfb hfs
  obtain ⟨B, hB⟩ := Triadic.exists_triadicM_sq_bound hd hX hXm hk₀ hm hα hfm hfb hfs
  have hlim (i j : Fin d) := Triadic.martingale_tendsto_two (hmart i j)
    (fun n => (hB n i j).1) (fun n => (hB n i j).2)
  let 𝒢 := fieldFiltration P X fun k => measurable_pi_iff.2 fun _ => (hXm k).of_uncurry_right
  let L (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of (fun i j => 𝒢.limitProcess
      (fun N ω => triadicM P X β N f ω i j) P ω)
  have hL : TendstoInL2 P (fun N => triadicM P X β N f) atTop L :=
    ⟨fun i j => (hlim i j).1, fun i j => (hlim i j).2.1⟩
  refine ⟨L, hL.1, hL.2, ?_, ?_⟩
  · have hae : ∀ᵐ ω ∂P, ∀ i j, Tendsto (fun N => triadicM P X β N f ω i j)
        atTop (𝓝 (L ω i j)) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hlim i j).2.2
    exact hae.mono fun ω hω => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (hω i)
  · refine tendsto_nhds_unique
      (hL.tendsto_matrixIntegral (.of_forall fun n i j => (hB n i j).1)) ?_
    exact tendsto_const_nhds.congr (fun n => (hmean n).symm)

end MatrixChaos.Provider
