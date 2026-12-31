module

import MatrixChaos.Provider.integral_funPairing_sepM_sq_le
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `integral_funPairing_sepM_sq_le`

Source: *Matrix multiplicative chaos*, `sections/10-pf-noise.tex:12-19`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- Lemma 10.1, second sentence: there is `C`, depending only on `(d, γ, k₀)`, such that for
every Borel `Φ : ℝ^d → ℝ^{d×d}` in `L²` which vanishes outside a ball `D`,
`E[⟨Φ, M_t⟩²] ≤ C (1 + |D|) ρ_t² ‖Φ‖²_{L²}` for `t ≥ 1` (setting of Section 10; `M_t` formed from
any jointly measurable version). -/
theorem integral_funPairing_sepM_sq_le (hd : 2 ≤ d) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {γ : ℝ} (hγ : (d : ℝ) ≤ γ) :
    ∃ C : ℝ, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ → IsRadial φ →
      ∀ β : ℝ, β ^ 2 = γ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
        (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsJointVersion hX β E' →
      ∀ (Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d))
        (r : ℝ), Measurable Φ → MemLp (fun x => frobNorm (Φ x)) 2 →
        (∀ x, x ∉ Metric.ball c r → Φ x = 0) → ∀ t : ℝ≥0, 1 ≤ t →
        Integrable (fun ω => funPairing Φ (E' t ω) ^ 2) P ∧
        ∫ ω, funPairing Φ (E' t ω) ^ 2 ∂P ≤
          C * (1 + (volume (Metric.ball c r)).toReal) * noiseRho d γ t ^ 2 *
            ∫ x, frobNorm (Φ x) ^ 2 :=
  by exact MatrixChaos.Provider.integral_funPairing_sepM_sq_le hd k₀ hγ

end MatrixChaos
