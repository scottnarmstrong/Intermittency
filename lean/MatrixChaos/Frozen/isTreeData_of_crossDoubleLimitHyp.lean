module

import MatrixChaos.Provider.isTreeData_of_crossDoubleLimitHyp
public import MatrixChaos.Frozen.Defs.CrossDoubleLimitHyp
public import MatrixChaos.Frozen.Defs.IsTreeData

/-! # `isTreeData_of_crossDoubleLimitHyp`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:309`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Theorem 3.6(iv), the first conclusion of (ii) under its hypothesis: let `R < ∞`, `ρ(γ) ≥ 0`
with `ρ e^{2γ u_i} ≤ R`, and let (e.double.hyp) hold with `τ(u_i)` in place of `γ u_i` and
`τ(ℓ_ij)` in place of `γ ℓ_ij`. Then the limits satisfy (e.tree.data). -/
theorem isTreeData_of_crossDoubleLimitHyp {m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin m → ℝ} (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ ρ γ ∧ ∀ i, ρ γ * Real.exp (2 * γ * u γ i) ≤ R)
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : CrossDoubleLimitHyp x u ρ lam lam₂) :
    IsTreeData lam lam₂ :=
  by exact MatrixChaos.Provider.isTreeData_of_crossDoubleLimitHyp hu hρ h

end MatrixChaos
