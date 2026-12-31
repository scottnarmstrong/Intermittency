module

public import IntermittentField.Inviscid.Bridge.Cutoff
public import IntermittentField.Inviscid.Coarse.Defs
public import IntermittentField.Inviscid.Limit.Linear
public import IntermittentField.Inviscid.PreA.Parameters
import IntermittentField.Inviscid.Limit.Sup
import IntermittentField.Inviscid.Negative.Path.Finite
import IntermittentField.Inviscid.Selection.Linf

/-!
# The event `Ω₂` of Lemma 7.3: definition and measurability

`sections/07-inviscid.tex:187-217`. With `ν_n = 2^{-n} σ₀` (`σ₀ = σ̄_0(0)`), `s₀ = 3γ/4`, `a = 9γ/8` (`ivbalExp`),
`Ω₂ = ivbalEvent M σ₀` is the set of `ω` in the regularity event with `K_{a,ν_n} < ∞` for all `n`,
`liminf (K_{a,ν_n} + R_{ν_n}²) < ∞` (07:206, (e.inv.liminf)), `Σ ν_n R_{ν_n}² < ∞` (the molecular term of
(e.inv.viscous)) and, for every coordinate vector `e_a`, `Σ_n B_n^a < ∞` where
`B_n^a = (√K_n R_n + √K_{n+1} R_{n+1})^{1-θ} ‖u^{ν_n}[e_a] - u^{ν_{n+1}}[e_a]‖_{L^∞}^θ` is the pathwise bound of
`ivneg_cauchy` for the consecutive differences in `H^{-s₀}` (the summability in 07:213-215, written for consecutive
differences so that no limit is needed). Everything is an explicit measurable function of `ω`. The depth `X_ν` of
(e.inv.liminf) is not part of the event.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The viscosities `ν_n = 2^{-n} σ₀` of Lemma 7.3 (07:188). -/
@[expose] noncomputable def ivbalNu (σ₀ : {v : ℝ // 0 < v}) (n : ℕ) : {v : ℝ // 0 < v} :=
  ⟨σ₀.1 / 2 ^ n, div_pos σ₀.2 (by positivity)⟩

/-- The exponent `a = 9γ/8` of `K_{a,ν}` in (e.inv.liminf). -/
@[expose] noncomputable def ivbalExp (M : ABKModel d) : ℝ := 9 * M.gamma / 8

/-- The interpolation parameter `θ = (s₀ - s₁)/(1 - s₁)` with `s₀ = 3γ/4` and `s₁ = 5γ/8`
(`9γ/8 < 2 s₁ < 2 s₀`). -/
@[expose] noncomputable def ivbalTheta (γ : ℝ) : ℝ := (γ / 8) / (1 - 5 * γ / 8)

/-- The amplitude `√K_n R_n + √K_{n+1} R_{n+1}` of `ivneg_cauchy` for the consecutive viscosities. -/
@[expose] noncomputable def ivbalAmp [NeZero d] (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) (n : ℕ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ n) ω).toReal * ivpre_R M (ivbalNu σ₀ n) ω +
    Real.sqrt (ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ (n + 1)) ω).toReal * ivpre_R M (ivbalNu σ₀ (n + 1)) ω)

/-- `‖u^{ν_n}[e_a] - u^{ν_{n+1}}[e_a]‖_{L^∞(□_0)}`. -/
@[expose] noncomputable def ivbalDelta [NeZero d] (σ₀ : {v : ℝ // 0 < v}) (a : Fin d) (n : ℕ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ ivlim_sol 0 (Pi.single a 1) ω (ivbalNu σ₀ n) x -
    ivlim_sol 0 (Pi.single a 1) ω (ivbalNu σ₀ (n + 1)) x) ⊤ (volume.restrict (cube 0 0))

/-- The pathwise bound (`ivneg_cauchy`, up to constants) of `‖1_D ∂_a (w^{ν_n} - w^{ν_{n+1}})‖_{H^{-s₀}}`. -/
@[expose] noncomputable def ivbalTerm [NeZero d] (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) (a : Fin d)
    (n : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ivbalAmp M σ₀ n ω ^ (1 - ivbalTheta M.gamma) * ivbalDelta σ₀ a n ω ^ ivbalTheta M.gamma

/-- **The event `Ω₂`** of Lemma 7.3 (07:187-217). -/
@[expose] noncomputable def ivbalEvent [NeZero d] (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) :
    Set (ℤ → ShellField d) :=
  {ω | ω ∈ ivbridge_regEvent M ∧ (∀ n, ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ n) ω ≠ ⊤) ∧
    liminf (fun n ↦ ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ n) ω +
      ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ n) ω) ^ 2) atTop ≠ ⊤ ∧
    (∀ a : Fin d, ∑' n, ivbalTerm M σ₀ a n ω ≠ ⊤) ∧
    ∑' n, ENNReal.ofReal (ivbalNu σ₀ n).1 * ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ n) ω) ^ 2 ≠ ⊤}

variable [NeZero d]

/-- `ω ↦ ‖u^ν[e] - u^μ[e]‖_{L^∞(□_0)}` is measurable. -/
theorem ivbal_measurable_delta (σ₀ : {v : ℝ // 0 < v}) (a : Fin d) (n : ℕ) :
    Measurable (ivbalDelta σ₀ a n) := by
  have e' : ivbalDelta σ₀ a n = fun ω ↦ ivselA_linf (ivderiv_w (Pi.single a 1) ω (ivbalNu σ₀ n).1 -
      ivderiv_w (Pi.single a 1) ω (ivbalNu σ₀ (n + 1)).1) :=
    funext fun ω ↦ ivselA_eLpNorm_diff _ ω _ _
  rw [e']
  exact ivlim_measurable_diff _ _ _

/-- The amplitude is measurable. -/
theorem ivbal_measurable_amp (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) (n : ℕ) :
    Measurable (ivbalAmp M σ₀ n) := by
  have hKR n : Measurable fun ω ↦ Real.sqrt (ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ n) ω).toReal *
      ivpre_R M (ivbalNu σ₀ n) ω :=
    (Real.continuous_sqrt.measurable.comp (ivneg_measurable_K M _ _).ennreal_toReal).mul
      (ivpre_measurable_R M _)
  exact ENNReal.measurable_ofReal.comp ((hKR n).add (hKR (n + 1)))

/-- Each term `B_n^a` of the series defining `Ω₂` is measurable. -/
theorem ivbal_measurable_term (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) (a : Fin d) (n : ℕ) :
    Measurable (ivbalTerm M σ₀ a n) :=
  ((ivbal_measurable_amp M σ₀ n).pow_const _).mul ((ivbal_measurable_delta σ₀ a n).pow_const _)


end IntermittentField
