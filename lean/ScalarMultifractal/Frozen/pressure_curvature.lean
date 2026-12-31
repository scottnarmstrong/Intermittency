module

import ScalarMultifractal.Provider.pressure_curvature
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.tiltedLogVariance

/-! # `pressure_curvature`

Source: *The multifractal structure*, `sections/02-results.tex:224-226`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.17 (curvature, `02-results.tex:224–226`), for `1/2 < q₀ < 1 < q₁`, `J = (q₀, q₁)`. `γ₀` (the
threshold of Theorem 3.7 for `q₀`, `q₁`), `C` and the constants `C_I` of the compact intervals
`I = [lo, hi] ⊂ J` are existential constants of the data, `q₀`, `q₁` (and `I`)). For `γ ≤ γ₀` and every law:
`μ_q` on `[q₀, q₁]` (value and uniqueness) is convex with one-sided derivatives `μ'_±` at every point of `J`,
and `μ''` is the measure on `J` with `μ''([r, s]) = μ'_+(s) − μ'_−(r) ≥ 0`; its atom at `1` is
`μ'_+(1) − μ'_−(1) ≥ 0`; `|μ''([r, s]) − 2a(s − r)| ≤ C_I γh^{−1/2}` (`a = 2γ/(d + 2)`) for `r ≤ s` in `I`;
`q ↦ μ_q` is affine on no interval of length larger than `C/√h` in `[q₀, q₁]`. For `μ = τ` or `μ = μ_ξ` (fixed
unit `ξ`), almost surely on `{μ(A_*) > 0}`, with `P_n(Q) = μ(Q)/μ(A_*) ∈ [0, 1]` on `𝒞_{−n−2}(A_*)` (one
positive; `n = k + 1`) and `v_n(q)` the variance of `log P_n(Q)` under the law `∝ P_n(Q)^q`
(`tiltedLogVariance`), the measures `(n log 3)⁻¹ v_n(q) dq` converge vaguely on `J` to `μ''`: for continuous
`φ` with compact support in `J` the integrands and `φ` are integrable and the integrals converge. -/
theorem pressure_curvature (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
    let J := Set.Ioo q0 q1
    ∃ γ0 C : ℝ, ∃ CI : ℝ → ℝ → ℝ, 0 < γ0 ∧ 0 < C ∧
      (∀ lo hi : ℝ, q0 < lo → lo ≤ hi → hi < q1 → 0 < CI lo hi) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let h : ℝ := blockLength κ γ
      let a : ℝ := 2 * γ / (d + 2)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ μe : ℝ → ℝ,
        (∀ q ∈ Set.Icc q0 q1, IsDissipationExponent M q (μe q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = μe q) ∧
        ConvexOn ℝ (Set.Icc q0 q1) μe ∧
        ∃ (dR dL : ℝ → ℝ) (ν2 : Measure ℝ),
          (∀ x ∈ J, HasDerivWithinAt μe (dR x) (Set.Ioi x) x ∧
            HasDerivWithinAt μe (dL x) (Set.Iio x) x) ∧
          ν2 Jᶜ = 0 ∧
          (∀ r ∈ J, ∀ s ∈ J, r ≤ s →
            0 ≤ dR s - dL r ∧ ν2 (Set.Icc r s) = ENNReal.ofReal (dR s - dL r)) ∧
          0 ≤ dR 1 - dL 1 ∧ ν2 {1} = ENNReal.ofReal (dR 1 - dL 1) ∧
          (∀ lo hi : ℝ, q0 < lo → hi < q1 → ∀ r s : ℝ, lo ≤ r → r ≤ s → s ≤ hi →
            |(ν2 (Set.Icc r s)).toReal - 2 * a * (s - r)| ≤ CI lo hi * γ * h ^ (-(1 / 2 : ℝ))) ∧
          (∀ r s : ℝ, q0 ≤ r → r < s → s ≤ q1 →
            (∃ α β : ℝ, ∀ q ∈ Set.Icc r s, μe q = α * q + β) → s - r ≤ C * h ^ (-(1 / 2 : ℝ))) ∧
          ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            let ρ := energyMeasureOf s (μ ω) hA
            let cells : ℕ → Finset (Set (Vec d)) :=
              fun k ↦ cubeCells 0 (-2) (-((k : ℤ) + 3)) (by omega)
            let Pn : Set (Vec d) → ℝ≥0∞ := fun Q ↦ ρ Q / ρ (cube 0 (-2))
            0 < ρ (cube 0 (-2)) →
            ∃ hPn : ∀ k : ℕ,
              (∀ Q ∈ cells k, Pn Q ≤ 1) ∧ ∃ Q ∈ cells k, 0 < Pn Q,
              ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ J →
                let f : ℕ → ℝ → ℝ := fun k q ↦
                  φ q * ((((k : ℝ) + 1) * Real.log 3)⁻¹ *
                    tiltedLogVariance (cells k) ⟨Pn, hPn k⟩ q)
                (∀ k, Integrable (f k)) ∧ Integrable φ ν2 ∧
                Tendsto (fun k ↦ ∫ q, f k q) atTop (𝓝 (∫ q, φ q ∂ν2)) :=
  by exact ScalarMultifractal.Provider.pressure_curvature d hd cstar hcstar κ hκ

end

end ScalarMultifractal
