module

import MatrixChaos.Provider.tendstoInL2_energyM_iff
public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.TendstoInL2

/-! # `tendstoInL2_energyM_iff`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:400`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.5(iv): under (K2), `σ_S² > 0` and `β ≠ 0`, for a bounded Borel set `A` with
`|A| > 0`, `𝓜_t(A)` converges in `L²(P)` as `t → ∞` if and only if `a_E < d` (for every jointly
measurable version). -/
theorem tendstoInL2_energyM_iff (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hAb : Bornology.IsBounded A) (hA0 : 0 < volume A) :
    (∃ L : Ω → Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun t : ℝ≥0 => energyM σS2 σΩ2 β E' t (A.indicator 1)) atTop L) ↔
      energyExponent d σS2 β < d :=
  by exact MatrixChaos.Provider.tendstoInL2_energyM_iff hd hS hΩ hk₀ hX hβ hE' hAm hAb hA0

end MatrixChaos
