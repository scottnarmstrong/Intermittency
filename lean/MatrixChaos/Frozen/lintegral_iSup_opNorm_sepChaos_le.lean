module

import MatrixChaos.Provider.lintegral_iSup_opNorm_sepChaos_le
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import MatrixChaos.Frozen.Defs.tensorAExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `lintegral_iSup_opNorm_sepChaos_le`

Source: *Matrix multiplicative chaos*, `sections/09-pf-energy.tex:22-29`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Lemma 9.1, (e.pf.bands): assume (K2) (with `κ₀ = 1`), the standing assumptions of Section 9
(`σ_S² > 0`, `β ≠ 0`), and `q ≥ 1`. There is `C < ∞`, depending only on `(d, 𝖢, β, k₀, q)`,
such that for all integers `n ≥ 0`, all `x` and `r ∈ (0, 1]`, with `B := B(x, r e^{-n})`,
`E[sup_{y ∈ B} |E_n(y)|^q] ≤ C e^{β² A_𝖢(q) n}` and
`E[sup_{y ∈ B} |E_n(y) - E_n(x)|^q] ≤ C r^q e^{β² A_𝖢(q) n}` (operator norm), for every version
`E'` which is continuous in `x`. -/
theorem lintegral_iSup_opNorm_sepChaos_le (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) {β : ℝ} (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) {q : ℝ}
    (hq : 1 ≤ q) :
    ∃ C : ℝ, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀)
        (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsJointVersion hX β E' → (∀ t ω, Continuous (E' t ω)) →
      ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r ≤ 1 →
        ∫⁻ ω, ⨆ y ∈ Metric.ball x (r * Real.exp (-(n : ℝ))),
            ENNReal.ofReal (matrixOpNorm (E' n ω y) ^ q) ∂P ≤
          ENNReal.ofReal (C * Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 q * n)) ∧
        ∫⁻ ω, ⨆ y ∈ Metric.ball x (r * Real.exp (-(n : ℝ))),
            ENNReal.ofReal (matrixOpNorm (E' n ω y - E' n ω x) ^ q) ∂P ≤
          ENNReal.ofReal (C * r ^ q * Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 q * n)) :=
  by exact MatrixChaos.Provider.lintegral_iSup_opNorm_sepChaos_le hd hS hΩ hβ k₀ hq

end MatrixChaos
