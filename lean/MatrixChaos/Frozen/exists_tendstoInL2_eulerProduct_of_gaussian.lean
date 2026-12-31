module

import MatrixChaos.Provider.exists_tendstoInL2_eulerProduct_of_gaussian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-! # `exists_tendstoInL2_eulerProduct_of_gaussian`

Source: *Matrix multiplicative chaos*, `sections/06-pf-brownian.tex:12-14`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- Existence of the `L²(P)` limit of the dyadic Euler products on `[0, Λ]` for a driver as in
Step 1 of the proof of Proposition 2.5 (06:12) and Lemma 6.1(ii): a continuous centred Gaussian
process on `[0, Λ]` with independent increments, `B(0) = 0` and
`E[B(τ)_kl B(τ)_k'l'] = ∫_0^τ Σ(ρ)_klk'l' dρ`, `Σ` measurable and bounded. (Non-vacuity of
Lemma 6.1(ii); 06:12–14.) -/
theorem exists_tendstoInL2_eulerProduct_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Λ : ℝ≥0) {C₀ : ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hBm : ∀ τ, Measurable (B τ)) (hBc : ∀ ω, ContinuousOn (fun τ => B τ ω) (Set.Iic Λ))
    (hB0 : ∀ᵐ ω ∂P, B 0 ω = 0) (hBg : IsGaussianProcess (fun τ : Set.Iic Λ => B τ) P)
    (hBi : HasIndepIncrements (fun τ : Set.Iic Λ => B τ) P)
    (hBe : ∀ τ ≤ Λ, ∀ k l, ∫ ω, B τ ω k l ∂P = 0)
    (hSigm : ∀ k l k' l', Measurable fun ρ => Sig ρ k l k' l')
    (hSigb : ∀ ρ ∈ Set.Icc (0 : ℝ) Λ, ∀ k l k' l', |Sig ρ k l k' l'| ≤ C₀)
    (hBcov : ∀ τ ≤ Λ, ∀ k l k' l',
      ∫ ω, B τ ω k l * B τ ω k' l' ∂P = ∫ ρ in (0 : ℝ)..τ, Sig ρ k l k' l') :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct B 1 Λ (2 ^ n)) atTop L :=
  by exact MatrixChaos.Provider.exists_tendstoInL2_eulerProduct_of_gaussian Λ hBm hBc hB0 hBg hBi hBe hSigm hSigb hBcov

end MatrixChaos
