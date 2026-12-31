module

public import MatrixChaos.Composition.Driver.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Flow drivers with `C^{k+2}` jets

`IsFlowDriverK k` is a flow driver (`sections/01-statements.tex:216-227`) whose increments are
`C^{k+2}` with diffusive moments of all jets of order `≤ k + 2`, and whose jets of order `≤ k + 1`
are centred. `IsFlowDriverK 1` is `IsFlowDriver` with centred jets of order `≤ 2` (which
`IsFlowDriver.integral_jets_eq_zero` proves from the moments).

The moment recursion for `D^iφ^π` needs the jets of the increments up to order `i`, centred
(centring of the order-`m` jet is the differentiation of `E[ΔV(y)] = 0` and costs one more moment
order); hence `D^iφ^π` is bounded in every `L^q` for `i ≤ k + 1`, and `D^iφ^π` converges for
`i ≤ k` (finite differences of `D^iφ^π` use the bound for `D^{i+1}φ^π`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A flow driver with `C^{k+2}` increments, moments of all jets of order `≤ k + 2`, and centred
jets of order `≤ k + 1`. -/
structure IsFlowDriverK (k : ℕ) (P : Measure Ω) (𝓕 : ℝ≥0 → MeasurableSpace Ω) (s₀ Λ : ℝ≥0)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop
    extends IsFlowDriver P 𝓕 s₀ Λ V where
  /-- Smoothness in `x` of order `k + 2`. -/
  smooth_k : ∀ u ω, ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (V u ω)
  /-- Moments of the jets of order `≤ k + 2`. -/
  moment_k : ∀ q : ℕ, ∃ C : ℝ, ∀ n ≤ k + 2, ∀ u u' x, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
    Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun y => V u' ω y - V u ω y) x‖ ^ q) P ∧
    ∫ ω, ‖iteratedFDeriv ℝ n (fun y => V u' ω y - V u ω y) x‖ ^ q ∂P ≤
      C * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2)
  /-- The jets of the increments of order `≤ k + 1` are centred. -/
  jet_centred : ∀ n ≤ k + 1, ∀ u u' x, s₀ ≤ u → u ≤ u' → u' ≤ Λ →
    ∫ ω, iteratedFDeriv ℝ n (fun y => V u' ω y - V u ω y) x ∂P = 0

/-- The increments of a `IsFlowDriverK k` are `C^{k+2}`. -/
theorem IsFlowDriverK.contDiff_increment {k : ℕ} {P : Measure Ω} {𝓕 : ℝ≥0 → MeasurableSpace Ω}
    {s₀ Λ : ℝ≥0} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (u u' : ℝ≥0) (ω : Ω) :
    ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) fun z => V u' ω z - V u ω z :=
  (h.smooth_k u' ω).sub (h.smooth_k u ω)

end MatrixChaos
