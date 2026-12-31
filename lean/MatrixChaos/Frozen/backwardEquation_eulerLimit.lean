module

import MatrixChaos.Provider.backwardEquation_eulerLimit
public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import Mathlib.Probability.BrownianMotion.Basic

/-! # `backwardEquation_eulerLimit`

Source: *Matrix multiplicative chaos*, `sections/06-pf-brownian.tex:64`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Lemma 6.1(ii), 06:64: the Euler limit `H` of a Step-1 driver `B` on `[0, Λ]` is `N(0)` for the solution `N` of the
backward equation `N(τ) = Id + ∫_τ^Λ N(ρ) B(d̂ρ)`, unique among continuous solutions adapted to the backward
filtration. -/
theorem backwardEquation_eulerLimit (Λ : ℝ≥0) (C₀ : ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ)
    (hBm : ∀ τ, Measurable (B τ)) (hBc : ∀ ω, ContinuousOn (fun τ => B τ ω) (Set.Iic Λ))
    (hB0 : ∀ᵐ ω ∂P, B 0 ω = 0) (hBg : IsGaussianProcess (fun τ : Set.Iic Λ => B τ) P)
    (hBi : HasIndepIncrements (fun τ : Set.Iic Λ => B τ) P) (hBe : ∀ τ ≤ Λ, ∀ k l, ∫ ω, B τ ω k l ∂P = 0)
    (hSigm : ∀ k l k' l', Measurable fun ρ => Sig ρ k l k' l')
    (hSigb : ∀ ρ ∈ Set.Icc (0 : ℝ) Λ, ∀ k l k' l', |Sig ρ k l k' l'| ≤ C₀)
    (hBcov : ∀ τ ≤ Λ, ∀ k l k' l', ∫ ω, B τ ω k l * B τ ω k' l' ∂P = ∫ ρ in (0 : ℝ)..τ, Sig ρ k l k' l')
    (H : Ω → Matrix (Fin d) (Fin d) ℝ) (hH : TendstoInL2 P (fun n : ℕ => eulerProduct B 1 Λ (2 ^ n)) atTop H) :
    let 𝓑 : ℝ≥0 → MeasurableSpace Ω := fun τ =>
      (⨆ ρ ∈ Set.Icc τ Λ, MeasurableSpace.comap (fun ω => B ρ ω - B τ ω) inferInstance) ⊔
        MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0}
    let IsSol : (ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) → Prop := fun N =>
      (∀ ω, ContinuousOn (fun τ => N τ ω) (Set.Iic Λ)) ∧ (∀ τ ≤ Λ, StronglyMeasurable[𝓑 τ] (N τ)) ∧
      ∀ τ ≤ Λ, ∀ i j, TendstoInMeasure P (fun n ω => stochSum 1 B N (fun _ _ => 1) τ Λ (2 ^ n) ω i j) atTop
        (fun ω => (N τ ω - 1) i j)
    (∃ N, IsSol N) ∧ ∀ N, IsSol N → N 0 =ᵐ[P] H :=
  by exact MatrixChaos.Provider.backwardEquation_eulerLimit Λ C₀ B Sig hBm hBc hB0 hBg hBi hBe hSigm hSigb hBcov H hH

end MatrixChaos
