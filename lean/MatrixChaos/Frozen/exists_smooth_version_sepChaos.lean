module

import MatrixChaos.Provider.exists_smooth_version_sepChaos
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `exists_smooth_version_sepChaos`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:351`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Proposition 4.3(i), third sentence (`01-statements.tex:351`): if `k₀` satisfies (K2) (with
`κ₀ = 1`), the separable ordered chaos has a version `E'` (jointly measurable in `(ω, x)` for each
`t`) which is smooth in `x`, invertible, and such that for every order `k` of derivation,
`1 ≤ q < ∞` and `T < ∞`, `sup_{t ≤ T, x} E[|∂^k E_t(x)|^q + |∂^k (E_t(x)⁻¹)|^q] < ∞`. Rendered
entrywise, with the norm of the `k`-th Fréchet derivative (which bounds every `∂^μ` with `|μ| = k`
and is bounded by their sum). -/
theorem exists_smooth_version_sepChaos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsJointVersion hX β E' ∧
      (∀ t ω i j, ContDiff ℝ (⊤ : ℕ∞) fun x => E' t ω x i j) ∧
      (∀ t ω x, (E' t ω x).det ≠ 0) ∧
      ∀ (k : ℕ) (q : ℝ), 1 ≤ q → ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ x i j,
        Integrable (fun ω => ‖iteratedFDeriv ℝ k (fun y => E' t ω y i j) x‖ ^ q) P ∧
        Integrable (fun ω => ‖iteratedFDeriv ℝ k (fun y => (E' t ω y)⁻¹ i j) x‖ ^ q) P ∧
        ∫ ω, ‖iteratedFDeriv ℝ k (fun y => E' t ω y i j) x‖ ^ q ∂P +
          ∫ ω, ‖iteratedFDeriv ℝ k (fun y => (E' t ω y)⁻¹ i j) x‖ ^ q ∂P ≤ C :=
  by exact MatrixChaos.Provider.exists_smooth_version_sepChaos hd hS hΩ hne hk₀ hX β

end MatrixChaos
