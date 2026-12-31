module

public import MatrixChaos.Frozen.Defs.compEulerFlow
public import MatrixChaos.Frozen.Defs.jacobian

/-! # `IsCompFlow`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:213-227`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `φ` is a flow of (e.comp.flow) with intensity `g` (Definition 3.2 and Proposition 3.3(i)): each
`φ_{s,t}(x)` is a random vector; for `s ≤ t` and every `x`, `φ_{s,t}(x)` is the `L²(P)` limit of the dyadic
Euler compositions (the solution of (e.comp.flow)); and for every `ω`, each `φ_{s,t}`, `s ≤ t`, is a `C¹`
diffeomorphism of `ℝ^d`, and `φ_{s,t}(x)` and `Dφ_{s,t}(x)` are continuous in `(s, t, x)` on `s ≤ t`. The
values for `s > t` are not used. The class `C^∞` of Proposition 3.3(i) is the separate theorem
`ae_contDiff_compFlow` (every statement of the paper about the flow uses only `C¹`). -/
structure IsCompFlow (P : Measure Ω)
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Each `φ_{s,t}(x)` is a random vector. -/
  measurable : ∀ s t x, Measurable fun ω => φ s t ω x
  /-- `φ_{s,t}(x)` is the `L²(P)` limit of the dyadic Euler compositions. -/
  tendsto_euler : ∀ s t, s ≤ t → ∀ x, MemLp (fun ω => φ s t ω x) 2 P ∧
    Tendsto (fun n : ℕ => eLpNorm (fun ω => compEulerFlow W g s t (2 ^ n) ω x - φ s t ω x) 2 P)
      atTop (𝓝 0)
  /-- For every `ω`, `φ_{s,t}` is a `C¹` diffeomorphism. -/
  diffeo : ∀ s t, s ≤ t → ∀ ω, ContDiff ℝ 1 (φ s t ω) ∧ Function.Bijective (φ s t ω) ∧
    ContDiff ℝ 1 (Function.invFun (φ s t ω))
  /-- Continuity in `(s, t, x)`. -/
  continuous : ∀ ω, ContinuousOn
    (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => φ p.1 p.2.1 ω p.2.2) {p | p.1 ≤ p.2.1}
  /-- Continuity of the Jacobian in `(s, t, x)`. -/
  continuous_jacobian : ∀ ω, ContinuousOn
    (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      jacobian (fun y => (φ p.1 p.2.1 ω y : Fin d → ℝ)) p.2.2) {p | p.1 ≤ p.2.1}

end MatrixChaos
