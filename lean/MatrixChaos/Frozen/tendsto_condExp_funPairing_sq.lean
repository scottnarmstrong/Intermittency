module

import MatrixChaos.Provider.tendsto_condExp_funPairing_sq
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.noiseConst
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.frob
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `tendsto_condExp_funPairing_sq`

Source: *Matrix multiplicative chaos*, `sections/10-pf-noise.tex:12-19`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Lemma 10.1, third sentence (e.pf.noise.var): if moreover `Φ` is bounded, then for every
`s ≥ 0`, almost surely
`ρ_t^{-2} E[⟨Φ, M_t - M_s⟩² | 𝓕_s] → (c_{γ,k₀}/d) ∫ tr(Φᵗ Φ d𝓜_s)` as `t → ∞`, where
`∫ tr(Φᵗ Φ d𝓜_s) = ∫ (Φ(x)ᵗ Φ(x)) : 𝓟_s(x) dx`. Conditional expectations are classes modulo null
sets, so the limit `t → ∞` is taken along every sequence `t_n → ∞`. -/
theorem tendsto_condExp_funPairing_sq (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ) {β : ℝ} (hγ : (d : ℝ) ≤ β ^ 2)
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hΦm : Measurable Φ) (hΦb : ∃ C, ∀ x, frobNorm (Φ x) ≤ C) {c : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hΦs : ∀ x, x ∉ Metric.ball c r → Φ x = 0) (s : ℝ≥0) {τ : ℕ → ℝ≥0}
    (hτ : Tendsto τ atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (noiseRho d (β ^ 2) (τ n))⁻¹ ^ 2 *
        P[fun ω' => (funPairing Φ (E' (τ n) ω') - funPairing Φ (E' s ω')) ^ 2 |
          augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) s] ω)
      atTop (𝓝 (noiseConst d (β ^ 2) k₀ / d *
        ∫ x, frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' s ω x))) :=
  by exact MatrixChaos.Provider.tendsto_condExp_funPairing_sq hd hk₀ hrad hγ hX hE' hΦm hΦb hΦs s hτ

end MatrixChaos
