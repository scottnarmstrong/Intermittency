module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-! # Flow drivers

`IsFlowDriver` is the package of properties of the noise used to construct the stochastic flow of
(e.comp.flow) (`sections/01-statements.tex:216-227`, `sections/07-pf-composition.tex:3`): a smooth
random field with increments independent of a filtration, centred, with all moments of the jets of
order `≤ 3` of the diffusive size, and with vanishing first-order drift. Both the forward noise and
the time-reversed noise of the composition chaos are instances.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A smooth random field driving a stochastic flow on `[s₀, Λ]`: increments after `u` are
independent of `𝓕 u`, centred, with all moments of the `n`-jets (`n ≤ 3`) of order
`(u' - u)^{q/2}`, and the zero first-order drift (`∑_k E[∂_k ΔV_i ΔV_k] = 0`). -/
structure IsFlowDriver (P : Measure Ω) (𝓕 : ℝ≥0 → MeasurableSpace Ω) (s₀ Λ : ℝ≥0)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The `σ`-algebras are sub-`σ`-algebras of the ambient one. -/
  le : ∀ u, 𝓕 u ≤ mΩ
  /-- They increase from `s₀` on. -/
  mono : ∀ u u', s₀ ≤ u → u ≤ u' → 𝓕 u ≤ 𝓕 u'
  /-- The increment from `s₀` to `u` is `𝓕 u`-measurable. -/
  adapted : ∀ u x, s₀ ≤ u → u ≤ Λ → Measurable[𝓕 u] fun ω => V u ω x - V s₀ ω x
  /-- Each `V_u(x)` is a random vector. -/
  measurable : ∀ u x, Measurable fun ω => V u ω x
  /-- Smoothness in `x`, for every `ω`. -/
  smooth : ∀ u ω, ContDiff ℝ 3 (V u ω)
  /-- The increments after `u` are independent of `𝓕 u`. -/
  indep : ∀ u u', s₀ ≤ u → u ≤ u' → u' ≤ Λ →
    Indep (⨆ x, MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance) (𝓕 u) P
  /-- The increments are centred. -/
  centred : ∀ u u' x, s₀ ≤ u → u ≤ u' → u' ≤ Λ → ∫ ω, (V u' ω x - V u ω x) ∂P = 0
  /-- Moments of the jets of the increments. -/
  moment : ∀ q : ℕ, ∃ C : ℝ, ∀ n ≤ 3, ∀ u u' x, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
    Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun y => V u' ω y - V u ω y) x‖ ^ q) P ∧
    ∫ ω, ‖iteratedFDeriv ℝ n (fun y => V u' ω y - V u ω y) x‖ ^ q ∂P ≤
      C * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2)
  /-- The first-order drift vanishes. -/
  drift_zero : ∀ u u' x, s₀ ≤ u → u ≤ u' → u' ≤ Λ → ∀ i, ∑ k : Fin d,
    ∫ ω, fderiv ℝ (fun y => (V u' ω y - V u ω y) i) x (EuclideanSpace.single k 1) *
      (V u' ω x - V u ω x) k ∂P = 0

/-- An increment between two times of `[s₀, r]` is `𝓕 r`-measurable. -/
theorem IsFlowDriver.measurable_increment {P : Measure Ω} {𝓕 : ℝ≥0 → MeasurableSpace Ω}
    {s₀ Λ : ℝ≥0} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsFlowDriver P 𝓕 s₀ Λ V) {a a' r : ℝ≥0} (ha : a ∈ Set.Icc s₀ r) (ha' : a' ∈ Set.Icc s₀ r)
    (hr : r ≤ Λ) (x : EuclideanSpace ℝ (Fin d)) : Measurable[𝓕 r] fun ω => V a' ω x - V a ω x := by
  have key : ∀ u ∈ Set.Icc s₀ r, Measurable[𝓕 r] fun ω => V u ω x - V s₀ ω x := fun u hu =>
    (h.adapted u x hu.1 (hu.2.trans hr)).mono (h.mono u r hu.1 hu.2) le_rfl
  simpa only [sub_sub_sub_cancel_right] using (key a' ha').fun_sub (key a ha)

end MatrixChaos
